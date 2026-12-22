import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/decode.bend as Dc
import ../../Wasm/shared/valid.bend as Vd
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/impl.bend as Wn
import ../impl.bend as BkEnd
import ../Ir/impl.bend as Ir
import ../Runtime/impl.bend as Rt
import ../Runtime/proof.bend as RP
import ../Runtime/subset_proof.bend as SubP
import ./impl.bend as Em
import ./table.bend as ET
import ./proof.bend as WEP
import ./module_proof.bend as EMP
import ./table_proof.bend as ETP

# Backend.WasmEmit.valid_bir_proof
# ================================
#
# Universal Wasm 3.0 binary decoding, validation, and `in_subset` proofs for
# arbitrary multi-def Bir modules emitted by `Emit.link` and
# `EmitTable.link_with_table`.
#
# Structure:
#   1. Core Bool / Nat / Word / List & Wasm.valid.go composition helpers
#   2. Universal Bir.Expr / Bir.Stmt / Bir.Func Wasm 3.0 validation
#      (`VBP.valid_expr`, `VBP.valid_exprs`, `VBP.valid_stmt`, `VBP.valid_func`)
#   3. Universal module-section decode round trips & `Emit.link` /
#      `EmitTable.link_with_table` decode (`VBP.decode_link`,
#      `VBP.decode_link_with_table`)
#   4. Universal `Wasm.valid.module` & `in_subset` proofs
#      (`VBP.valid_link`, `VBP.valid_link_with_table`,
#       `VBP.link_in_subset`, `VBP.link_session_in_subset`,
#       `VBP.link_with_table_in_subset`, `VBP.link_with_table_session_in_subset`)

# 1. Core Helpers & Validation Combinators
# ----------------------------------------

def VBP.i32() -> Sx.Wasm.Valtype:
  EMP.EMP.i32()

def VBP.i64() -> Sx.Wasm.Valtype:
  EMP.EMP.i64()

def VBP.ft(-G: Type, h: {False{} == True{} : Bool}) -> G:
  WEP.WEP.ft(G, h)

def VBP.and_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      VBP.ft({False{} == True{} : Bool}, h)

def VBP.and_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      VBP.ft({b == True{} : Bool}, h)

def VBP.and_intro(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def VBP.cmp_fin_eq(a: Bool) -> {Word.cmp.fin(a, a, EQ{}) == EQ{} : Cmp}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def VBP.word_cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, VBP.word_cmp_refl(p, t)) :
            {Word.cmp.fin(a, a, _) == EQ{} : Cmp}
          VBP.cmp_fin_eq(a)

def VBP.u32_eq_refl(x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, VBP.word_cmp_refl(32n, w)) :
        {Cmp.is_eq(_) == True{} : Bool}
      {==}

def VBP.word_cmp_pad_lt(n: Nat, +m: Nat, w: Word(n), +hi: Word(m),
  h: {Word.cmp(m, Word.zero(m), hi) == LT{} : Cmp}
) -> {Word.cmp(Nat.add(n, m), Sd.Word.pad(n, m, w), Sd.Word.cat(n, m, Word.zero(n), hi)) == LT{} : Cmp}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          h
    case 1n+(+p):
      match w:
        case WCon{+a, +t}:
          %Equal.sym(Cmp,
            Word.cmp(Nat.add(p, m), Sd.Word.pad(p, m, t), Sd.Word.cat(p, m, Word.zero(p), hi)),
            LT{}, VBP.word_cmp_pad_lt(p, m, t, hi, h)) :
            {Word.cmp.fin(a, False{}, _) == LT{} : Cmp}
          {==}

def VBP.offset_u32_ok(off: U32) ->
  {Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, Em.Emit.u32_to_w64(off)) == True{} : Bool}:
  match off:
    case U32{+w}:
      %Equal.sym(Cmp,
        Word.cmp(64n, Sd.Word.pad(32n, 32n, w), Sd.Word.cat(32n, 32n, Word.zero(32n), Vd.Wasm.valid.bit(32n, 0n))),
        LT{}, VBP.word_cmp_pad_lt(32n, 32n, w, Vd.Wasm.valid.bit(32n, 0n), {==})) :
        {Cmp.is_lt(_) == True{} : Bool}
      {==}

def VBP.wasm_put_same.if(
  -A: Data, +x: A, +rest: List<&2, A>, +i: U32, +y: A, z: Bool,
  h: {Vd.Wasm.at.if(A, z, x, u => Vd.Wasm.at(A, rest, U32.sub(i, 1))) == Some{y} : Maybe<&2, A>},
  ih: @hh: {Vd.Wasm.at(A, rest, U32.sub(i, 1)) == Some{y} : Maybe<&2, A>} -> {Vd.Wasm.put(A, rest, U32.sub(i, 1), y) == rest : List<&2, A>}
) -> {Vd.Wasm.put.if(A, z, x, y, rest, u => Vd.Wasm.put(A, rest, U32.sub(i, 1), y)) == Con{x, rest} : List<&2, A>}:
  match z:
    case True{}:
      +exy = Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, x), Some{x}, Some{y}, h)
      Equal.cong(A, List<&2, A>, a => Con{a, rest}, y, x, Equal.sym(A, x, y, exy))
    case False{}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r},
        Vd.Wasm.put(A, rest, U32.sub(i, 1), y), rest, ih(h))

def VBP.wasm_put_same(-A: Data, xs: List<&2, A>, +i: U32, +y: A,
  h: {Vd.Wasm.at(A, xs, i) == Some{y} : Maybe<&2, A>}
) -> {Vd.Wasm.put(A, xs, i, y) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      VBP.wasm_put_same.if(A, x, rest, i, y, U32.is_zero(i), h,
        hh => VBP.wasm_put_same(A, rest, U32.sub(i, 1), y, hh))

# Compositional sequencing for Wasm.valid.go
# ------------------------------------------

def VBP.valid_go_append_if_ok(
  ok: Bool, +c: Vd.Wasm.Ctx, +s: Vd.Wasm.Stack, +rest: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>,
  ih: @+e: Vd.Wasm.Stack -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e) ==
    Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(rest, c, e), e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.if(ok, u => Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, s)) ==
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
        Vd.Wasm.valid.if(ok, u => Vd.Wasm.valid.go(rest, c, s)),
        e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      ih(s)

def VBP.valid_go_append_blk.of(
  +c: Vd.Wasm.Ctx, +ps: List<&2, Sx.Wasm.Valtype>, +rs: List<&2, Sx.Wasm.Valtype>, +loop: Bool,
  mb: Maybe<&2, Vd.Wasm.Stack>,
  body: Vd.Wasm.Ctx -> Vd.Wasm.Stack -> List<&2, Sx.Wasm.Valtype> -> Bool,
  +rest: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>,
  ih: @+e: Vd.Wasm.Stack -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e) ==
    Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(rest, c, e), e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}
) -> {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, mb,
        +b => Vd.Wasm.valid.if(body(Vd.Wasm.Ctx.label(c, Bool.pick(List<&2, Sx.Wasm.Valtype>, loop, ps, rs)), Vd.Wasm.valid.enter(ps, b), rs),
          u => Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, Vd.Wasm.valid.pushes(rs, b)))) ==
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
        Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, mb,
          +b => Vd.Wasm.valid.if(body(Vd.Wasm.Ctx.label(c, Bool.pick(List<&2, Sx.Wasm.Valtype>, loop, ps, rs)), Vd.Wasm.valid.enter(ps, b), rs),
            u => Vd.Wasm.valid.go(rest, c, Vd.Wasm.valid.pushes(rs, b)))),
        e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}:
  match mb:
    case None{}:
      {==}
    case Some{+b}:
      +ok = body(Vd.Wasm.Ctx.label(c, Bool.pick(List<&2, Sx.Wasm.Valtype>, loop, ps, rs)), Vd.Wasm.valid.enter(ps, b), rs)
      VBP.valid_go_append_if_ok(ok, c, Vd.Wasm.valid.pushes(rs, b), rest, ys, ih)

def VBP.valid_go_append_blk(
  +c: Vd.Wasm.Ctx, ft: Maybe<&2, Sx.Wasm.Functype>, +loop: Bool, +s: Vd.Wasm.Stack,
  body: Vd.Wasm.Ctx -> Vd.Wasm.Stack -> List<&2, Sx.Wasm.Valtype> -> Bool,
  +rest: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>,
  ih: @+e: Vd.Wasm.Stack -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e) ==
    Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(rest, c, e), e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.block(c, ft, loop, s, body, e => Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e)) ==
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
        Vd.Wasm.valid.block(c, ft, loop, s, body, e => Vd.Wasm.valid.go(rest, c, e)),
        e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}:
  match ft:
    case None{}:
      {==}
    case Some{Sx.Wasm.Functype{+ps, +rs}}:
      VBP.valid_go_append_blk.of(c, ps, rs, loop, Vd.Wasm.valid.pops(c, s, ps), body, rest, ys, ih)

def VBP.valid_go_append_if(
  +c: Vd.Wasm.Ctx, ma: Maybe<&2, Vd.Wasm.Stack>, +bt: Sx.Wasm.Blocktype,
  +then: List<&2, Sx.Wasm.Instr>, +else: List<&2, Sx.Wasm.Instr>,
  +rest: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>,
  ih: @+e: Vd.Wasm.Stack -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e) ==
    Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(rest, c, e), e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}
) -> {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, ma,
        a => Vd.Wasm.valid.block(c, Vd.Wasm.valid.blocktype(c, bt), False{}, a,
          +d => +b => +rs => Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(then, d, b), rs) && Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(else, d, b), rs),
          e => Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e))) ==
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
        Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, ma,
          a => Vd.Wasm.valid.block(c, Vd.Wasm.valid.blocktype(c, bt), False{}, a,
            +d => +b => +rs => Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(then, d, b), rs) && Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(else, d, b), rs),
            e => Vd.Wasm.valid.go(rest, c, e))),
        e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}:
  match ma:
    case None{}:
      {==}
    case Some{+a}:
      VBP.valid_go_append_blk(c, Vd.Wasm.valid.blocktype(c, bt), False{}, a,
        +d => +b => +rs => Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(then, d, b), rs) && Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(else, d, b), rs),
        rest, ys, ih)

def VBP.valid_go_append_step(
  ms: Maybe<&2, Vd.Wasm.Stack>, +c: Vd.Wasm.Ctx, +rest: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>,
  ih: @+e: Vd.Wasm.Stack -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e) ==
    Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(rest, c, e), e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}
) -> {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, ms, e => Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e)) ==
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
        Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, ms, e => Vd.Wasm.valid.go(rest, c, e)),
        e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}:
  match ms:
    case None{}:
      {==}
    case Some{+e}:
      ih(e)

def VBP.valid_go_append_try(
  ok: Bool, +c: Vd.Wasm.Ctx, +bt: Sx.Wasm.Blocktype, +body: List<&2, Sx.Wasm.Instr>,
  +s: Vd.Wasm.Stack, +rest: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>,
  ih: @+e: Vd.Wasm.Stack -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e) ==
    Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(rest, c, e), e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.if(ok, u => Vd.Wasm.valid.block(c, Vd.Wasm.valid.blocktype(c, bt), False{}, s,
        +d => b => rs => Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, b), rs),
        e => Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e))) ==
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
        Vd.Wasm.valid.if(ok, u => Vd.Wasm.valid.block(c, Vd.Wasm.valid.blocktype(c, bt), False{}, s,
          +d => b => rs => Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, b), rs),
          e => Vd.Wasm.valid.go(rest, c, e))),
        e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      VBP.valid_go_append_blk(c, Vd.Wasm.valid.blocktype(c, bt), False{}, s,
        +d => b => rs => Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, b), rs),
        rest, ys, ih)

def VBP.valid_go_append_instr(
  i: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>, +c: Vd.Wasm.Ctx, +s: Vd.Wasm.Stack,
  ih: @+e: Vd.Wasm.Stack -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, rest, ys), c, e) ==
    Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(rest, c, e), e2 => Vd.Wasm.valid.go(ys, c, e2)) : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.go(Con{i, List.append(&2, Sx.Wasm.Instr, rest, ys)}, c, s) ==
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(Con{i, rest}, c, s), e => Vd.Wasm.valid.go(ys, c, e)) : Maybe<&2, Vd.Wasm.Stack>}:
  match i:
    case Sx.Wasm.Instr.block{+bt, +body}:
      VBP.valid_go_append_blk(c, Vd.Wasm.valid.blocktype(c, bt), False{}, s,
        +d => b => rs => Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, b), rs), rest, ys, ih)
    case Sx.Wasm.Instr.loop{+bt, +body}:
      VBP.valid_go_append_blk(c, Vd.Wasm.valid.blocktype(c, bt), True{}, s,
        +d => b => rs => Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(body, d, b), rs), rest, ys, ih)
    case Sx.Wasm.Instr.if{+bt, +then, +else}:
      VBP.valid_go_append_if(c, Vd.Wasm.valid.pop(Vd.Wasm.Ctx.canon(c), s, Vd.Wasm.valid.i32()),
        bt, then, else, rest, ys, ih)
    case Sx.Wasm.Instr.try_table{+bt, +catches, +body}:
      VBP.valid_go_append_try(Vd.Wasm.valid.is_catches(catches, c), c, bt, body, s, rest, ys, ih)
    case Sx.Wasm.Instr.const{v}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.const{v}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.unop{t, op}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.unop{t, op}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.binop{t, op}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.binop{t, op}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.eqz{t}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.eqz{t}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.relop{t, op}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.relop{t, op}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.cvtop{to, op, from}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.cvtop{to, op, from}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.vec{op}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.vec{op}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.ref_null{ht}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.ref_null{ht}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.ref_is_null{}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.ref_is_null{}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.ref_as_non_null{}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.ref_as_non_null{}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.ref_func{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.ref_func{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.nop{}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.nop{}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.unreachable{}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.unreachable{}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.drop{}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.drop{}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.select{t}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.select{t}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.local_get{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.local_get{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.local_set{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.local_set{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.local_tee{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.local_tee{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.global_get{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.global_get{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.global_set{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.global_set{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.table_get{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.table_get{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.table_set{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.table_set{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.table_size{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.table_size{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.table_grow{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.table_grow{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.table_fill{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.table_fill{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.table_copy{x, y}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.table_copy{x, y}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.table_init{x, e}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.table_init{x, e}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.elem_drop{e}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.elem_drop{e}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.load{t, p, ma}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.load{t, p, ma}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.store{t, b, ma}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.store{t, b, ma}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.vload{h, ma}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.vload{h, ma}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.vload_lane{b, ma, l}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.vload_lane{b, ma, l}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.vstore{ma}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.vstore{ma}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.vstore_lane{b, ma, l}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.vstore_lane{b, ma, l}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.memory_size{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.memory_size{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.memory_grow{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.memory_grow{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.memory_fill{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.memory_fill{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.memory_copy{x, y}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.memory_copy{x, y}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.memory_init{x, d}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.memory_init{x, d}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.data_drop{d}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.data_drop{d}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.br{l}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.br{l}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.br_if{l}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.br_if{l}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.br_table{ls, d}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.br_table{ls, d}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.br_on_null{l}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.br_on_null{l}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.br_on_non_null{l}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.br_on_non_null{l}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.return{}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.return{}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.call{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.call{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.call_ref{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.call_ref{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.call_indirect{t, x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.call_indirect{t, x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.return_call{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.return_call{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.return_call_ref{x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.return_call_ref{x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.return_call_indirect{t, x}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.return_call_indirect{t, x}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.throw{tag}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.throw{tag}, s), c, rest, ys, ih)
    case Sx.Wasm.Instr.throw_ref{}:
      VBP.valid_go_append_step(Vd.Wasm.valid.step(c, Sx.Wasm.Instr.throw_ref{}, s), c, rest, ys, ih)

# Compositional sequencing for Wasm.valid.go: validating (xs ++ ys) equals
# validating xs then chaining ys on the resulting stack.
def VBP.valid_go_append(
  xs: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>, +c: Vd.Wasm.Ctx, +s: Vd.Wasm.Stack
) -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, xs, ys), c, s) ==
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(xs, c, s), e => Vd.Wasm.valid.go(ys, c, e)) : Maybe<&2, Vd.Wasm.Stack>}:
  match xs:
    case Nil{}:
      {==}
    case Con{i, +rest}:
      VBP.valid_go_append_instr(i, rest, ys, c, s, +e => VBP.valid_go_append(rest, ys, c, e))

def VBP.valid_go_seq(
  +xs: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>, +c: Vd.Wasm.Ctx,
  +s0: Vd.Wasm.Stack, +s1: Vd.Wasm.Stack, +res: Maybe<&2, Vd.Wasm.Stack>,
  h1: {Vd.Wasm.valid.go(xs, c, s0) == Some{s1} : Maybe<&2, Vd.Wasm.Stack>},
  h2: {Vd.Wasm.valid.go(ys, c, s1) == res : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, xs, ys), c, s0) == res : Maybe<&2, Vd.Wasm.Stack>}:
  Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go(List.append(&2, Sx.Wasm.Instr, xs, ys), c, s0),
    Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(xs, c, s0), e => Vd.Wasm.valid.go(ys, c, e)),
    res,
    VBP.valid_go_append(xs, ys, c, s0),
    Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
      Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.go(xs, c, s0), e => Vd.Wasm.valid.go(ys, c, e)),
      Vd.Wasm.valid.go(ys, c, s1),
      res,
      Equal.cong(Maybe<&2, Vd.Wasm.Stack>, Maybe<&2, Vd.Wasm.Stack>,
        m => Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, m, e => Vd.Wasm.valid.go(ys, c, e)),
        Vd.Wasm.valid.go(xs, c, s0), Some{s1}, h1),
      h2))

# Stack helpers for popping/pushing k copies of i64
# -------------------------------------------------

def VBP.push_i64s(k: Nat, vals: List<&2, Vd.Wasm.Operand>) -> List<&2, Vd.Wasm.Operand>:
  match k:
    case 0n:
      vals
    case 1n+p:
      Con{Vd.Wasm.Operand.val{VBP.i64()}, VBP.push_i64s(p, vals)}

def VBP.push_i64s_succ(k: Nat, +vals: List<&2, Vd.Wasm.Operand>) ->
  {VBP.push_i64s(k, Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}) == VBP.push_i64s(1n+k, vals) : List<&2, Vd.Wasm.Operand>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, Vd.Wasm.Operand>, List<&2, Vd.Wasm.Operand>,
        r => Con{Vd.Wasm.Operand.val{VBP.i64()}, r},
        VBP.push_i64s(p, Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}),
        VBP.push_i64s(1n+p, vals), VBP.push_i64s_succ(p, vals))

def VBP.repeat_i64_snoc(k: Nat, +acc: List<&2, Sx.Wasm.Valtype>) ->
  {List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k), Con{VBP.i64(), acc}) ==
    Con{VBP.i64(), List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k), acc)} : List<&2, Sx.Wasm.Valtype>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, Sx.Wasm.Valtype>, List<&2, Sx.Wasm.Valtype>,
        r => Con{VBP.i64(), r},
        List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(p), Con{VBP.i64(), acc}),
        Con{VBP.i64(), List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(p), acc)},
        VBP.repeat_i64_snoc(p, acc))

def VBP.rev_go_repeat_i64(k: Nat, +acc: List<&2, Sx.Wasm.Valtype>) ->
  {List.reverse.go(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k), acc) ==
    List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k), acc) : List<&2, Sx.Wasm.Valtype>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, Sx.Wasm.Valtype>,
        List.reverse.go(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(p), Con{VBP.i64(), acc}),
        List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(p), Con{VBP.i64(), acc}),
        Con{VBP.i64(), List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(p), acc)},
        VBP.rev_go_repeat_i64(p, Con{VBP.i64(), acc}),
        VBP.repeat_i64_snoc(p, acc))

def VBP.rev_repeat_i64(+k: Nat) ->
  {List.reverse(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k)) == EMP.EMP.repeat_i64(k) : List<&2, Sx.Wasm.Valtype>}:
  Equal.trans(List<&2, Sx.Wasm.Valtype>,
    List.reverse.go(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k), []),
    List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k), []),
    EMP.EMP.repeat_i64(k),
    VBP.rev_go_repeat_i64(k, []),
    WEP.WEP.app_nil(Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k)))

def VBP.pops_go_repeat_i64(
  +canon: List<&2, U32>, k: Nat, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>
) -> {Vd.Wasm.valid.pops.go(canon, EMP.EMP.repeat_i64(k), Vd.Wasm.Stack{VBP.push_i64s(k, vals), poly, locs}) ==
      Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      VBP.pops_go_repeat_i64(canon, p, vals, poly, locs)

def VBP.pops_repeat_i64(
  +c: Vd.Wasm.Ctx, +k: Nat, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>
) -> {Vd.Wasm.valid.pops(c, Vd.Wasm.Stack{VBP.push_i64s(k, vals), poly, locs}, EMP.EMP.repeat_i64(k)) ==
      Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, List.reverse(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k)), EMP.EMP.repeat_i64(k), VBP.rev_repeat_i64(k)) :
    {Vd.Wasm.valid.pops.go(Vd.Wasm.Ctx.canon(c), _, Vd.Wasm.Stack{VBP.push_i64s(k, vals), poly, locs}) ==
     Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  VBP.pops_go_repeat_i64(Vd.Wasm.Ctx.canon(c), k, vals, poly, locs)

# 2. Universal Bir.Expr / Bir.Stmt / Bir.Func Validation
# ------------------------------------------------------

# Decidable Bir context check (copyable equality witness, invariant under label push)
def VBP.is_mem_i32(m: Maybe<&2, Sx.Wasm.Addrtype>) -> Bool:
  match m:
    case Some{Sx.Wasm.Addrtype.i32{}}:
      True{}
    case _:
      False{}

def VBP.is_global_mut_i32(m: Maybe<&2, Sx.Wasm.Globaltype>) -> Bool:
  match m:
    case Some{Sx.Wasm.Globaltype{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}}:
      True{}
    case _:
      False{}

def VBP.is_i64_list(ts: List<&2, Sx.Wasm.Valtype>, k: Nat) -> Bool:
  match ts k:
    case Nil{} 0n:
      True{}
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, rest} 1n+p:
      VBP.is_i64_list(rest, p)
    case _ _:
      False{}

def VBP.is_ft_i64(m: Maybe<&2, Sx.Wasm.Functype>, k: Nat) -> Bool:
  match m:
    case Some{Sx.Wasm.Functype{ps, Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, Nil{}}}}:
      VBP.is_i64_list(ps, k)
    case _:
      False{}

def VBP.is_bir_ctx(+c: Vd.Wasm.Ctx) -> Bool:
  VBP.is_mem_i32(Vd.Wasm.valid.mem(c, 0)) &&
    (VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n) &&
    (VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
    (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n))))

def VBP.valid_func_of_ctx_label(c: Vd.Wasm.Ctx, ts: List<&2, Sx.Wasm.Valtype>, m: Maybe<&2, U32>) ->
  {Vd.Wasm.valid.func.of(Vd.Wasm.Ctx.label(c, ts), m) == Vd.Wasm.valid.func.of(c, m) : Maybe<&2, Sx.Wasm.Functype>}:
  match c m:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} None{}:
      {==}
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _} Some{_}:
      {==}

def VBP.valid_func_ctx_label(c: Vd.Wasm.Ctx, +ts: List<&2, Sx.Wasm.Valtype>, +x: U32) ->
  {Vd.Wasm.valid.func(Vd.Wasm.Ctx.label(c, ts), x) == Vd.Wasm.valid.func(c, x) : Maybe<&2, Sx.Wasm.Functype>}:
  match c:
    case Vd.Wasm.Ctx{+t, +cn, +fs, +tb, +ms, +gs, +tg, +el, +dt, +rf, +lb, +rt}:
      VBP.valid_func_of_ctx_label(Vd.Wasm.Ctx{t, cn, fs, tb, ms, gs, tg, el, dt, rf, lb, rt}, ts, Vd.Wasm.at(U32, fs, x))

def VBP.is_bir_ctx_label(c: Vd.Wasm.Ctx, +ts: List<&2, Sx.Wasm.Valtype>) ->
  {VBP.is_bir_ctx(Vd.Wasm.Ctx.label(c, ts)) == VBP.is_bir_ctx(c) : Bool}:
  match c:
    case Vd.Wasm.Ctx{+t, +cn, +fs, +tb, +ms, +gs, +tg, +el, +dt, +rf, +lb, +rt}:
      +c0 = {Vd.Wasm.Ctx{t, cn, fs, tb, ms, gs, tg, el, dt, rf, lb, rt} : Vd.Wasm.Ctx}
      +c1 = {Vd.Wasm.Ctx{t, cn, fs, tb, ms, gs, tg, el, dt, rf, Con{ts, lb}, rt} : Vd.Wasm.Ctx}
      %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(c1, 6), Vd.Wasm.valid.func(c0, 6),
        VBP.valid_func_ctx_label(c0, ts, 6)) :
        {(VBP.is_mem_i32(Vd.Wasm.valid.mem(c1, 0)) &&
          (VBP.is_ft_i64(_, 3n) &&
          (VBP.is_ft_i64(Vd.Wasm.valid.func(c1, 7), 2n) &&
          (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c1, 3)) &&
          VBP.is_i64_list(Vd.Wasm.Ctx.ret(c1), 1n))))) == VBP.is_bir_ctx(c0) : Bool}
      %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(c1, 7), Vd.Wasm.valid.func(c0, 7),
        VBP.valid_func_ctx_label(c0, ts, 7)) :
        {(VBP.is_mem_i32(Vd.Wasm.valid.mem(c1, 0)) &&
          (VBP.is_ft_i64(Vd.Wasm.valid.func(c0, 6), 3n) &&
          (VBP.is_ft_i64(_, 2n) &&
          (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c1, 3)) &&
          VBP.is_i64_list(Vd.Wasm.Ctx.ret(c1), 1n))))) == VBP.is_bir_ctx(c0) : Bool}
      {==}

def VBP.bir_ctx_label(+c: Vd.Wasm.Ctx, +ts: List<&2, Sx.Wasm.Valtype>, h: {VBP.is_bir_ctx(c) == True{} : Bool}) ->
  {VBP.is_bir_ctx(Vd.Wasm.Ctx.label(c, ts)) == True{} : Bool}:
  Equal.trans(Bool, VBP.is_bir_ctx(Vd.Wasm.Ctx.label(c, ts)), VBP.is_bir_ctx(c), True{},
    VBP.is_bir_ctx_label(c, ts), h)

def VBP.push_empty_labels(n: Nat, c: Vd.Wasm.Ctx) -> Vd.Wasm.Ctx:
  match n:
    case 0n:
      c
    case 1n+p:
      Vd.Wasm.Ctx.label(VBP.push_empty_labels(p, c), [])

def VBP.bir_ctx_push_labels(n: Nat, +c: Vd.Wasm.Ctx, +h: {VBP.is_bir_ctx(c) == True{} : Bool}) ->
  {VBP.is_bir_ctx(VBP.push_empty_labels(n, c)) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      VBP.bir_ctx_label(VBP.push_empty_labels(p, c), [], VBP.bir_ctx_push_labels(p, c, h))

# Projection lemmas from decidable predicates to exact equalities
def VBP.mem_i32_eq(m: Maybe<&2, Sx.Wasm.Addrtype>, h: {VBP.is_mem_i32(m) == True{} : Bool}) ->
  {m == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}:
  match m:
    case None{}:
      VBP.ft({None{} == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}, h)
    case Some{Sx.Wasm.Addrtype.i32{}}:
      {==}
    case Some{Sx.Wasm.Addrtype.i64{}}:
      VBP.ft({Some{Sx.Wasm.Addrtype.i64{}} == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}, h)

def VBP.global_mut_i32_eq(m: Maybe<&2, Sx.Wasm.Globaltype>, h: {VBP.is_global_mut_i32(m) == True{} : Bool}) ->
  {m == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>}:
  match m:
    case None{}:
      VBP.ft({None{} == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>}, h)
    case Some{Sx.Wasm.Globaltype{False{}, t}}:
      VBP.ft({Some{Sx.Wasm.Globaltype{False{}, t}} == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>}, h)
    case Some{Sx.Wasm.Globaltype{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}}:
      {==}
    case Some{Sx.Wasm.Globaltype{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}}:
      VBP.ft({Some{Sx.Wasm.Globaltype{True{}, VBP.i64()}} == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>}, h)
    case Some{Sx.Wasm.Globaltype{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}}}:
      VBP.ft({Some{Sx.Wasm.Globaltype{True{}, Vd.Wasm.valid.f32()}} == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>}, h)
    case Some{Sx.Wasm.Globaltype{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}}}:
      VBP.ft({Some{Sx.Wasm.Globaltype{True{}, Vd.Wasm.valid.f64()}} == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>}, h)
    case Some{Sx.Wasm.Globaltype{True{}, Sx.Wasm.Valtype.v128{}}}:
      VBP.ft({Some{Sx.Wasm.Globaltype{True{}, Vd.Wasm.valid.v128()}} == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>}, h)
    case Some{Sx.Wasm.Globaltype{True{}, Sx.Wasm.Valtype.ref{nl, ht}}}:
      VBP.ft({Some{Sx.Wasm.Globaltype{True{}, Sx.Wasm.Valtype.ref{nl, ht}}} == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>}, h)

def VBP.i64_list_eq(ts: List<&2, Sx.Wasm.Valtype>, k: Nat, h: {VBP.is_i64_list(ts, k) == True{} : Bool}) ->
  {ts == EMP.EMP.repeat_i64(k) : List<&2, Sx.Wasm.Valtype>}:
  match ts k:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      VBP.ft({Nil{} == EMP.EMP.repeat_i64(1n+p) : List<&2, Sx.Wasm.Valtype>}, h)
    case Con{t, rest} 0n:
      VBP.ft({Con{t, rest} == Nil{} : List<&2, Sx.Wasm.Valtype>}, h)
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, rest} 1n+p:
      Equal.cong(List<&2, Sx.Wasm.Valtype>, List<&2, Sx.Wasm.Valtype>, r => Con{VBP.i64(), r},
        rest, EMP.EMP.repeat_i64(p), VBP.i64_list_eq(rest, p, h))
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, rest} 1n+p:
      VBP.ft({Con{VBP.i32(), rest} == EMP.EMP.repeat_i64(1n+p) : List<&2, Sx.Wasm.Valtype>}, h)
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}, rest} 1n+p:
      VBP.ft({Con{Vd.Wasm.valid.f32(), rest} == EMP.EMP.repeat_i64(1n+p) : List<&2, Sx.Wasm.Valtype>}, h)
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}, rest} 1n+p:
      VBP.ft({Con{Vd.Wasm.valid.f64(), rest} == EMP.EMP.repeat_i64(1n+p) : List<&2, Sx.Wasm.Valtype>}, h)
    case Con{Sx.Wasm.Valtype.v128{}, rest} 1n+p:
      VBP.ft({Con{Vd.Wasm.valid.v128(), rest} == EMP.EMP.repeat_i64(1n+p) : List<&2, Sx.Wasm.Valtype>}, h)
    case Con{Sx.Wasm.Valtype.ref{nl, ht}, rest} 1n+p:
      VBP.ft({Con{Sx.Wasm.Valtype.ref{nl, ht}, rest} == EMP.EMP.repeat_i64(1n+p) : List<&2, Sx.Wasm.Valtype>}, h)

def VBP.ft_i64_eq(m: Maybe<&2, Sx.Wasm.Functype>, +k: Nat, h: {VBP.is_ft_i64(m, k) == True{} : Bool}) ->
  {m == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}:
  match m:
    case None{}:
      VBP.ft({None{} == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}, h)
    case Some{Sx.Wasm.Functype{ps, Nil{}}}:
      VBP.ft({Some{Sx.Wasm.Functype{ps, Nil{}}} == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}, h)
    case Some{Sx.Wasm.Functype{ps, Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, Nil{}}}}:
      Equal.cong(List<&2, Sx.Wasm.Valtype>, Maybe<&2, Sx.Wasm.Functype>,
        p => Some{Sx.Wasm.Functype{p, [VBP.i64()]}}, ps, EMP.EMP.repeat_i64(k), VBP.i64_list_eq(ps, k, h))
    case Some{Sx.Wasm.Functype{ps, Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}, Con{r2, rs}}}}:
      VBP.ft({Some{Sx.Wasm.Functype{ps, Con{VBP.i64(), Con{r2, rs}}}} == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}, h)
    case Some{Sx.Wasm.Functype{ps, Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, rs}}}:
      VBP.ft({Some{Sx.Wasm.Functype{ps, Con{VBP.i32(), rs}}} == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}, h)
    case Some{Sx.Wasm.Functype{ps, Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}, rs}}}:
      VBP.ft({Some{Sx.Wasm.Functype{ps, Con{Vd.Wasm.valid.f32(), rs}}} == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}, h)
    case Some{Sx.Wasm.Functype{ps, Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}, rs}}}:
      VBP.ft({Some{Sx.Wasm.Functype{ps, Con{Vd.Wasm.valid.f64(), rs}}} == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}, h)
    case Some{Sx.Wasm.Functype{ps, Con{Sx.Wasm.Valtype.v128{}, rs}}}:
      VBP.ft({Some{Sx.Wasm.Functype{ps, Con{Vd.Wasm.valid.v128(), rs}}} == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}, h)
    case Some{Sx.Wasm.Functype{ps, Con{Sx.Wasm.Valtype.ref{nl, ht}, rs}}}:
      VBP.ft({Some{Sx.Wasm.Functype{ps, Con{Sx.Wasm.Valtype.ref{nl, ht}, rs}}} == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}, h)

def VBP.bir_ctx_mem(+c: Vd.Wasm.Ctx, h: {VBP.is_bir_ctx(c) == True{} : Bool}) ->
  {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}:
  VBP.mem_i32_eq(Vd.Wasm.valid.mem(c, 0),
    VBP.and_l(VBP.is_mem_i32(Vd.Wasm.valid.mem(c, 0)),
      VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n) &&
      (VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
      (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
      VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n))), h))

def VBP.bir_ctx_f6(+c: Vd.Wasm.Ctx, h: {VBP.is_bir_ctx(c) == True{} : Bool}) ->
  {Vd.Wasm.valid.func(c, 6) == Some{RP.RP.ft_i64_3()} : Maybe<&2, Sx.Wasm.Functype>}:
  +h1 = VBP.and_r(VBP.is_mem_i32(Vd.Wasm.valid.mem(c, 0)),
    VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n) &&
    (VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
    (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n))), h)
  VBP.ft_i64_eq(Vd.Wasm.valid.func(c, 6), 3n,
    VBP.and_l(VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n),
      VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
      (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
      VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n)), h1))

def VBP.bir_ctx_f7(+c: Vd.Wasm.Ctx, h: {VBP.is_bir_ctx(c) == True{} : Bool}) ->
  {Vd.Wasm.valid.func(c, 7) == Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>}:
  +h1 = VBP.and_r(VBP.is_mem_i32(Vd.Wasm.valid.mem(c, 0)),
    VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n) &&
    (VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
    (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n))), h)
  +h2 = VBP.and_r(VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n),
    VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
    (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n)), h1)
  VBP.ft_i64_eq(Vd.Wasm.valid.func(c, 7), 2n,
    VBP.and_l(VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n),
      VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
      VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n), h2))

def VBP.bir_ctx_g3(+c: Vd.Wasm.Ctx, h: {VBP.is_bir_ctx(c) == True{} : Bool}) ->
  {Vd.Wasm.valid.global(c, 3) == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>}:
  +h1 = VBP.and_r(VBP.is_mem_i32(Vd.Wasm.valid.mem(c, 0)),
    VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n) &&
    (VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
    (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n))), h)
  +h2 = VBP.and_r(VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n),
    VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
    (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n)), h1)
  +h3 = VBP.and_r(VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n),
    VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n), h2)
  VBP.global_mut_i32_eq(Vd.Wasm.valid.global(c, 3),
    VBP.and_l(VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)),
      VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n), h3))

def VBP.bir_ctx_ret(+c: Vd.Wasm.Ctx, h: {VBP.is_bir_ctx(c) == True{} : Bool}) ->
  {Vd.Wasm.Ctx.ret(c) == [VBP.i64()] : List<&2, Sx.Wasm.Valtype>}:
  +h1 = VBP.and_r(VBP.is_mem_i32(Vd.Wasm.valid.mem(c, 0)),
    VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n) &&
    (VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
    (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n))), h)
  +h2 = VBP.and_r(VBP.is_ft_i64(Vd.Wasm.valid.func(c, 6), 3n),
    VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n) &&
    (VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n)), h1)
  +h3 = VBP.and_r(VBP.is_ft_i64(Vd.Wasm.valid.func(c, 7), 2n),
    VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)) &&
    VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n), h2)
  VBP.i64_list_eq(Vd.Wasm.Ctx.ret(c), 1n,
    VBP.and_r(VBP.is_global_mut_i32(Vd.Wasm.valid.global(c, 3)),
      VBP.is_i64_list(Vd.Wasm.Ctx.ret(c), 1n), h3))

def VBP.is_local_i64.of(m: Maybe<&2, Vd.Wasm.Local>) -> Bool:
  match m:
    case Some{Vd.Wasm.Local{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}}:
      True{}
    case _:
      False{}

def VBP.is_local_i64(locs: List<&2, Vd.Wasm.Local>, r: Nat) -> Bool:
  VBP.is_local_i64.of(Vd.Wasm.at(Vd.Wasm.Local, locs, U32.from_nat(r)))

def VBP.local_i64_at.of(m: Maybe<&2, Vd.Wasm.Local>, h: {VBP.is_local_i64.of(m) == True{} : Bool}) ->
  {m == Some{Vd.Wasm.Local{True{}, VBP.i64()}} : Maybe<&2, Vd.Wasm.Local>}:
  match m:
    case None{}:
      VBP.ft({None{} == Some{Vd.Wasm.Local{True{}, VBP.i64()}} : Maybe<&2, Vd.Wasm.Local>}, h)
    case Some{Vd.Wasm.Local{False{}, t}}:
      VBP.ft({Some{Vd.Wasm.Local{False{}, t}} == Some{Vd.Wasm.Local{True{}, VBP.i64()}} : Maybe<&2, Vd.Wasm.Local>}, h)
    case Some{Vd.Wasm.Local{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}}}:
      {==}
    case Some{Vd.Wasm.Local{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}}:
      VBP.ft({Some{Vd.Wasm.Local{True{}, VBP.i32()}} == Some{Vd.Wasm.Local{True{}, VBP.i64()}} : Maybe<&2, Vd.Wasm.Local>}, h)
    case Some{Vd.Wasm.Local{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}}}:
      VBP.ft({Some{Vd.Wasm.Local{True{}, Vd.Wasm.valid.f32()}} == Some{Vd.Wasm.Local{True{}, VBP.i64()}} : Maybe<&2, Vd.Wasm.Local>}, h)
    case Some{Vd.Wasm.Local{True{}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}}}:
      VBP.ft({Some{Vd.Wasm.Local{True{}, Vd.Wasm.valid.f64()}} == Some{Vd.Wasm.Local{True{}, VBP.i64()}} : Maybe<&2, Vd.Wasm.Local>}, h)
    case Some{Vd.Wasm.Local{True{}, Sx.Wasm.Valtype.v128{}}}:
      VBP.ft({Some{Vd.Wasm.Local{True{}, Vd.Wasm.valid.v128()}} == Some{Vd.Wasm.Local{True{}, VBP.i64()}} : Maybe<&2, Vd.Wasm.Local>}, h)
    case Some{Vd.Wasm.Local{True{}, Sx.Wasm.Valtype.ref{nl, ht}}}:
      VBP.ft({Some{Vd.Wasm.Local{True{}, Sx.Wasm.Valtype.ref{nl, ht}}} == Some{Vd.Wasm.Local{True{}, VBP.i64()}} : Maybe<&2, Vd.Wasm.Local>}, h)

def VBP.local_i64_at(+locs: List<&2, Vd.Wasm.Local>, +r: Nat, h: {VBP.is_local_i64(locs, r) == True{} : Bool}) ->
  {Vd.Wasm.at(Vd.Wasm.Local, locs, U32.from_nat(r)) == Some{Vd.Wasm.Local{True{}, VBP.i64()}} : Maybe<&2, Vd.Wasm.Local>}:
  VBP.local_i64_at.of(Vd.Wasm.at(Vd.Wasm.Local, locs, U32.from_nat(r)), h)

def VBP.is_label_empty(m: Maybe<&2, List<&2, Sx.Wasm.Valtype>>) -> Bool:
  match m:
    case Some{Nil{}}:
      True{}
    case _:
      False{}

def VBP.label_empty_eq(m: Maybe<&2, List<&2, Sx.Wasm.Valtype>>, h: {VBP.is_label_empty(m) == True{} : Bool}) ->
  {m == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}:
  match m:
    case None{}:
      VBP.ft({None{} == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}, h)
    case Some{Nil{}}:
      {==}
    case Some{Con{x, xs}}:
      VBP.ft({Some{Con{x, xs}} == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}, h)

def VBP.is_table0_for.of(+canon: List<&2, U32>, mt: Maybe<&2, Sx.Wasm.Tabletype>, type_idx: U32) -> Bool:
  match mt:
    case Some{Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i32{}, _, _, ht}}:
      Vd.Wasm.valid.is_heap_sub(canon, ht, Sx.Wasm.Heaptype.idx{type_idx})
    case _:
      False{}

def VBP.is_table0_for(+c: Vd.Wasm.Ctx, type_idx: U32) -> Bool:
  VBP.is_table0_for.of(Vd.Wasm.Ctx.canon(c), Vd.Wasm.valid.table(c, 0), type_idx)

# Bir.Expr well-formedness: every local.get refers to a set i64 local
def VBP.expr_wf(+locs: List<&2, Vd.Wasm.Local>, e: Ir.Bir.Expr) -> Bool:
  match e:
    case Ir.Bir.Expr.const64{_}:
      True{}
    case Ir.Bir.Expr.get{r}:
      VBP.is_local_i64(locs, r)
    case Ir.Bir.Expr.op{_, a, b}:
      VBP.expr_wf(locs, a) && VBP.expr_wf(locs, b)
    case Ir.Bir.Expr.eqz{a}:
      VBP.expr_wf(locs, a)
    case Ir.Bir.Expr.load64{addr, _}:
      VBP.expr_wf(locs, addr)
    case Ir.Bir.Expr.load32{addr, _}:
      VBP.expr_wf(locs, addr)
    case Ir.Bir.Expr.simd_eq{a, b, len}:
      VBP.expr_wf(locs, a) && (VBP.expr_wf(locs, b) && VBP.expr_wf(locs, len))
    case Ir.Bir.Expr.hash64{ptr, len}:
      VBP.expr_wf(locs, ptr) && VBP.expr_wf(locs, len)

def VBP.exprs_wf(+locs: List<&2, Vd.Wasm.Local>, es: List<&2, Ir.Bir.Expr>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      VBP.expr_wf(locs, h) && VBP.exprs_wf(locs, t)

# Bir.Stmt well-formedness (first argument s shrinks on every recursive call)
def VBP.stmt_wf.go(s: Ir.Bir.Stmt, arity: Maybe<&2, Nat>, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>) -> Bool:
  match s arity:
    case Ir.Bir.Stmt.nop{} None{}:
      True{}
    case Ir.Bir.Stmt.nop{} Some{0n}:
      True{}
    case Ir.Bir.Stmt.nop{} Some{1n+_}:
      False{}
    case Ir.Bir.Stmt.seq{a, b} None{}:
      VBP.stmt_wf.go(a, None{}, c, locs) && VBP.stmt_wf.go(b, None{}, c, locs)
    case Ir.Bir.Stmt.seq{_, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.set{r, val} None{}:
      VBP.expr_wf(locs, val) && VBP.is_local_i64(locs, r)
    case Ir.Bir.Stmt.set{_, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.store64{addr, _, val} None{}:
      VBP.expr_wf(locs, addr) && VBP.expr_wf(locs, val)
    case Ir.Bir.Stmt.store64{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.store32{addr, _, val} None{}:
      VBP.expr_wf(locs, addr) && VBP.expr_wf(locs, val)
    case Ir.Bir.Stmt.store32{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.mem_copy{dst, src, len} None{}:
      VBP.expr_wf(locs, dst) && (VBP.expr_wf(locs, src) && VBP.expr_wf(locs, len))
    case Ir.Bir.Stmt.mem_copy{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.if{cond, yes, no} None{}:
      +d = Vd.Wasm.Ctx.label(c, [])
      VBP.expr_wf(locs, cond) && (VBP.stmt_wf.go(yes, None{}, d, locs) && VBP.stmt_wf.go(no, None{}, d, locs))
    case Ir.Bir.Stmt.if{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.while{cond, body} None{}:
      +d = Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), [])
      VBP.expr_wf(locs, cond) && VBP.stmt_wf.go(body, None{}, d, locs)
    case Ir.Bir.Stmt.while{_, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.switch{scrut, arms, +count, fallback} None{}:
      +n = U32.to_nat(count)
      +c1 = Vd.Wasm.Ctx.label(c, [])
      +c2 = Vd.Wasm.Ctx.label(c1, [])
      +cn = VBP.push_empty_labels(n, c2)
      VBP.expr_wf(locs, scrut) &&
        (VBP.is_label_empty(Vd.Wasm.valid.label(cn, count)) &&
        (Vd.Wasm.valid.is_br_labels(WEP.WEP.u32_range(n, 0), cn, 0n, Vd.Wasm.Stack{[], False{}, locs}) &&
        (VBP.stmt_wf.go(arms, Some{n}, c2, locs) &&
        VBP.stmt_wf.go(fallback, None{}, c1, locs))))
    case Ir.Bir.Stmt.switch{_, _, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.arm{_, _, _} None{}:
      False{}
    case Ir.Bir.Stmt.arm{_, _, _} Some{0n}:
      False{}
    case Ir.Bir.Stmt.arm{body, next, exit_depth} Some{1n+(+m)}:
      +cm = VBP.push_empty_labels(m, c)
      VBP.stmt_wf.go(body, None{}, cm, locs) &&
        (VBP.is_label_empty(Vd.Wasm.valid.label(cm, exit_depth)) &&
        VBP.stmt_wf.go(next, Some{m}, c, locs))
    case Ir.Bir.Stmt.call{fn_idx, +args, dst} None{}:
      VBP.exprs_wf(locs, args) &&
        (VBP.is_ft_i64(Vd.Wasm.valid.func(c, fn_idx), List.length(&2, Ir.Bir.Expr, args)) &&
        VBP.is_local_i64(locs, dst))
    case Ir.Bir.Stmt.call{_, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.call_ref{fn_ref, +type_idx, +args, dst} None{}:
      VBP.exprs_wf(locs, args) &&
        (VBP.expr_wf(locs, fn_ref) &&
        (VBP.is_table0_for(c, type_idx) &&
        (VBP.is_ft_i64(Vd.Wasm.valid.functype(c, type_idx), List.length(&2, Ir.Bir.Expr, args)) &&
        VBP.is_local_i64(locs, dst))))
    case Ir.Bir.Stmt.call_ref{_, _, _, _} Some{_}:
      False{}
    case Ir.Bir.Stmt.ret{val} None{}:
      VBP.expr_wf(locs, val)
    case Ir.Bir.Stmt.ret{_} Some{_}:
      False{}
    case Ir.Bir.Stmt.halt{_} None{}:
      True{}
    case Ir.Bir.Stmt.halt{_} Some{_}:
      False{}

def VBP.stmt_wf(+c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, s: Ir.Bir.Stmt) -> Bool:
  VBP.stmt_wf.go(s, None{}, c, locs)

# Validation of Bir.Op: pops [i64, i64] and pushes [i64]
def VBP.valid_op(
  +c: Vd.Wasm.Ctx, op: Ir.Bir.Op, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>
) -> {Vd.Wasm.valid.go(WEP.WEP.spec_op(op), c,
        Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}}, poly, locs}) ==
      Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  match op:
    case Ir.Bir.Op.add{}: {==}
    case Ir.Bir.Op.sub{}: {==}
    case Ir.Bir.Op.mul{}: {==}
    case Ir.Bir.Op.and{}: {==}
    case Ir.Bir.Op.or{}: {==}
    case Ir.Bir.Op.xor{}: {==}
    case Ir.Bir.Op.shl{}: {==}
    case Ir.Bir.Op.shr_u{}: {==}
    case Ir.Bir.Op.eq{}: {==}
    case Ir.Bir.Op.ne{}: {==}
    case Ir.Bir.Op.lt_u{}: {==}
    case Ir.Bir.Op.le_u{}: {==}
    case Ir.Bir.Op.gt_u{}: {==}
    case Ir.Bir.Op.ge_u{}: {==}

def VBP.u32_from_64() -> {U32.from_nat(64n) == 64 : U32}:
  {==}

def VBP.u32_from_32() -> {U32.from_nat(32n) == 32 : U32}:
  {==}

def VBP.is_align_3_64() -> {Vd.Wasm.valid.is_align(3, 64n) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(64n), 64, VBP.u32_from_64()) :
    {U32.is_le(3, U32.from_nat(Nat.sub(U32.log2(_), 3n))) == True{} : Bool}
  {==}

def VBP.is_align_2_32() -> {Vd.Wasm.valid.is_align(2, 32n) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(32n), 32, VBP.u32_from_32()) :
    {U32.is_le(2, U32.from_nat(Nat.sub(U32.log2(_), 3n))) == True{} : Bool}
  {==}

def VBP.memop_of_some(
  +at: Sx.Wasm.Addrtype, +al: U32, +off: Word(64n), +n: Nat, f: Sx.Wasm.Valtype -> Sx.Wasm.Functype,
  h1: {Vd.Wasm.valid.is_align(al, n) == True{} : Bool},
  h2: {Vd.Wasm.valid.is_offset(at, off) == True{} : Bool}
) -> {Vd.Wasm.valid.memop.of(Some{at}, al, off, n, f) == Some{f(Vd.Wasm.valid.addr(at))} : Maybe<&2, Sx.Wasm.Functype>}:
  %Equal.sym(Bool, Vd.Wasm.valid.is_align(al, n), True{}, h1) :
    {Vd.Wasm.valid.when(Sx.Wasm.Functype, _ && Vd.Wasm.valid.is_offset(at, off), f(Vd.Wasm.valid.addr(at))) == Some{f(Vd.Wasm.valid.addr(at))} : Maybe<&2, Sx.Wasm.Functype>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_offset(at, off), True{}, h2) :
    {Vd.Wasm.valid.when(Sx.Wasm.Functype, True{} && _, f(Vd.Wasm.valid.addr(at))) == Some{f(Vd.Wasm.valid.addr(at))} : Maybe<&2, Sx.Wasm.Functype>}
  {==}

def VBP.valid_load64_tail(
  +c: Vd.Wasm.Ctx, +off: U32, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.go([WEP.WEP.i32_wrap_i64(),
        Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}],
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}) ==
      Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +s1 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i32()}, vals}, poly, locs} : Vd.Wasm.Stack}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem(c, 0), Some{Sx.Wasm.Addrtype.i32{}}, hmem) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.apply(c,
        Vd.Wasm.valid.memop.of(_, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at], [VBP.i64()]}),
        s1),
      e => Some{e}) ==
     Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>,
    Vd.Wasm.valid.memop.of(Some{Sx.Wasm.Addrtype.i32{}}, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at], [VBP.i64()]}),
    Some{Sx.Wasm.Functype{[VBP.i32()], [VBP.i64()]}},
    VBP.memop_of_some(Sx.Wasm.Addrtype.i32{}, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at], [VBP.i64()]},
      VBP.is_align_3_64(), VBP.offset_u32_ok(off))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, s1), e => Some{e}) ==
     Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_load32_tail(
  +c: Vd.Wasm.Ctx, +off: U32, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.go([WEP.WEP.i32_wrap_i64(),
        Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}],
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}) ==
      Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +s1 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i32()}, vals}, poly, locs} : Vd.Wasm.Stack}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem(c, 0), Some{Sx.Wasm.Addrtype.i32{}}, hmem) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.apply(c,
        Vd.Wasm.valid.memop.of(_, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at], [VBP.i64()]}),
        s1),
      e => Some{e}) ==
     Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>,
    Vd.Wasm.valid.memop.of(Some{Sx.Wasm.Addrtype.i32{}}, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at], [VBP.i64()]}),
    Some{Sx.Wasm.Functype{[VBP.i32()], [VBP.i64()]}},
    VBP.memop_of_some(Sx.Wasm.Addrtype.i32{}, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at], [VBP.i64()]},
      VBP.is_align_2_32(), VBP.offset_u32_ok(off))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, s1), e => Some{e}) ==
     Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_call_i64(
  +c: Vd.Wasm.Ctx, +fn_idx: U32, +k: Nat, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hf: {Vd.Wasm.valid.func(c, fn_idx) == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.call{fn_idx}], c,
        Vd.Wasm.Stack{VBP.push_i64s(k, vals), poly, locs}) ==
      Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +s0 = {Vd.Wasm.Stack{VBP.push_i64s(k, vals), poly, locs} : Vd.Wasm.Stack}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.func(c, fn_idx),
    Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}}, hf) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, s0), e => Some{e}) ==
     Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.pops(c, s0, EMP.EMP.repeat_i64(k)),
    Some{Vd.Wasm.Stack{vals, poly, locs}},
    VBP.pops_repeat_i64(c, k, vals, poly, locs)) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.pushes([VBP.i64()], b), _),
      e => Some{e}) ==
     Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

# THEOREM 1: Every well-formed Bir.Expr validates under Wasm.valid.go, pushing
# [i64] onto any stack (reachable or polymorphic) while preserving locals.
def VBP.valid_expr(
  +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, e: Ir.Bir.Expr,
  +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool,
  +hctx: {VBP.is_bir_ctx(c) == True{} : Bool},
  +hwf: {VBP.expr_wf(locs, e) == True{} : Bool}
) -> {Vd.Wasm.valid.go(WEP.WEP.spec_expr(e), c, Vd.Wasm.Stack{vals, poly, locs}) ==
      Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  match e:
    case Ir.Bir.Expr.const64{_}:
      {==}
    case Ir.Bir.Expr.get{+r}:
      %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, locs, U32.from_nat(r)),
        Some{Vd.Wasm.Local{True{}, VBP.i64()}}, VBP.local_i64_at(locs, r, hwf)) :
        {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
          Vd.Wasm.valid.local_get.of(_, Vd.Wasm.Stack{vals, poly, locs}), e => Some{e}) ==
         Some{Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
      {==}
    case Ir.Bir.Expr.op{+op, +a, +b}:
      +ha = VBP.and_l(VBP.expr_wf(locs, a), VBP.expr_wf(locs, b), hwf)
      +hb = VBP.and_r(VBP.expr_wf(locs, a), VBP.expr_wf(locs, b), hwf)
      +s1 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs} : Vd.Wasm.Stack}
      +s2 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}}, poly, locs} : Vd.Wasm.Stack}
      VBP.valid_go_seq(WEP.WEP.spec_expr(a), WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op)),
        c, Vd.Wasm.Stack{vals, poly, locs}, s1, Some{s1},
        VBP.valid_expr(c, locs, a, vals, poly, hctx, ha),
        VBP.valid_go_seq(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op), c, s1, s2, Some{s1},
          VBP.valid_expr(c, locs, b, Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, hctx, hb),
          VBP.valid_op(c, op, vals, poly, locs)))
    case Ir.Bir.Expr.eqz{+a}:
      +s1 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs} : Vd.Wasm.Stack}
      VBP.valid_go_seq(WEP.WEP.spec_expr(a),
        [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, WEP.WEP.i64_extend_i32_u()],
        c, Vd.Wasm.Stack{vals, poly, locs}, s1, Some{s1},
        VBP.valid_expr(c, locs, a, vals, poly, hctx, hwf),
        {==})
    case Ir.Bir.Expr.load64{+addr, +off}:
      +s1 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs} : Vd.Wasm.Stack}
      VBP.valid_go_seq(WEP.WEP.spec_expr(addr),
        [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}],
        c, Vd.Wasm.Stack{vals, poly, locs}, s1, Some{s1},
        VBP.valid_expr(c, locs, addr, vals, poly, hctx, hwf),
        VBP.valid_load64_tail(c, off, vals, poly, locs, VBP.bir_ctx_mem(c, hctx)))
    case Ir.Bir.Expr.load32{+addr, +off}:
      +s1 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs} : Vd.Wasm.Stack}
      VBP.valid_go_seq(WEP.WEP.spec_expr(addr),
        [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}],
        c, Vd.Wasm.Stack{vals, poly, locs}, s1, Some{s1},
        VBP.valid_expr(c, locs, addr, vals, poly, hctx, hwf),
        VBP.valid_load32_tail(c, off, vals, poly, locs, VBP.bir_ctx_mem(c, hctx)))
    case Ir.Bir.Expr.simd_eq{+a, +b, +len}:
      +ha = VBP.and_l(VBP.expr_wf(locs, a), VBP.expr_wf(locs, b) && VBP.expr_wf(locs, len), hwf)
      +hbl = VBP.and_r(VBP.expr_wf(locs, a), VBP.expr_wf(locs, b) && VBP.expr_wf(locs, len), hwf)
      +hb = VBP.and_l(VBP.expr_wf(locs, b), VBP.expr_wf(locs, len), hbl)
      +hl = VBP.and_r(VBP.expr_wf(locs, b), VBP.expr_wf(locs, len), hbl)
      +v1 = {Con{Vd.Wasm.Operand.val{VBP.i64()}, vals} : List<&2, Vd.Wasm.Operand>}
      +v2 = {Con{Vd.Wasm.Operand.val{VBP.i64()}, v1} : List<&2, Vd.Wasm.Operand>}
      +v3 = {Con{Vd.Wasm.Operand.val{VBP.i64()}, v2} : List<&2, Vd.Wasm.Operand>}
      VBP.valid_go_seq(WEP.WEP.spec_expr(a),
        WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{6}])),
        c, Vd.Wasm.Stack{vals, poly, locs}, Vd.Wasm.Stack{v1, poly, locs}, Some{Vd.Wasm.Stack{v1, poly, locs}},
        VBP.valid_expr(c, locs, a, vals, poly, hctx, ha),
        VBP.valid_go_seq(WEP.WEP.spec_expr(b),
          WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{6}]),
          c, Vd.Wasm.Stack{v1, poly, locs}, Vd.Wasm.Stack{v2, poly, locs}, Some{Vd.Wasm.Stack{v1, poly, locs}},
          VBP.valid_expr(c, locs, b, v1, poly, hctx, hb),
          VBP.valid_go_seq(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{6}],
            c, Vd.Wasm.Stack{v2, poly, locs}, Vd.Wasm.Stack{v3, poly, locs}, Some{Vd.Wasm.Stack{v1, poly, locs}},
            VBP.valid_expr(c, locs, len, v2, poly, hctx, hl),
            VBP.valid_call_i64(c, 6, 3n, vals, poly, locs, VBP.bir_ctx_f6(c, hctx)))))
    case Ir.Bir.Expr.hash64{+ptr, +len}:
      +hp = VBP.and_l(VBP.expr_wf(locs, ptr), VBP.expr_wf(locs, len), hwf)
      +hl = VBP.and_r(VBP.expr_wf(locs, ptr), VBP.expr_wf(locs, len), hwf)
      +v1 = {Con{Vd.Wasm.Operand.val{VBP.i64()}, vals} : List<&2, Vd.Wasm.Operand>}
      +v2 = {Con{Vd.Wasm.Operand.val{VBP.i64()}, v1} : List<&2, Vd.Wasm.Operand>}
      VBP.valid_go_seq(WEP.WEP.spec_expr(ptr),
        WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{7}]),
        c, Vd.Wasm.Stack{vals, poly, locs}, Vd.Wasm.Stack{v1, poly, locs}, Some{Vd.Wasm.Stack{v1, poly, locs}},
        VBP.valid_expr(c, locs, ptr, vals, poly, hctx, hp),
        VBP.valid_go_seq(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{7}],
          c, Vd.Wasm.Stack{v1, poly, locs}, Vd.Wasm.Stack{v2, poly, locs}, Some{Vd.Wasm.Stack{v1, poly, locs}},
          VBP.valid_expr(c, locs, len, v1, poly, hctx, hl),
          VBP.valid_call_i64(c, 7, 2n, vals, poly, locs, VBP.bir_ctx_f7(c, hctx))))

# Expression list validation: pushes |es| copies of i64 onto the stack
def VBP.valid_exprs(
  +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, es: List<&2, Ir.Bir.Expr>,
  +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool,
  +hctx: {VBP.is_bir_ctx(c) == True{} : Bool},
  +hwf: {VBP.exprs_wf(locs, es) == True{} : Bool}
) -> {Vd.Wasm.valid.go(WEP.WEP.spec_exprs(es), c, Vd.Wasm.Stack{vals, poly, locs}) ==
      Some{Vd.Wasm.Stack{VBP.push_i64s(List.length(&2, Ir.Bir.Expr, es), vals), poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  match es:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hh = VBP.and_l(VBP.expr_wf(locs, h), VBP.exprs_wf(locs, t), hwf)
      +ht = VBP.and_r(VBP.expr_wf(locs, h), VBP.exprs_wf(locs, t), hwf)
      +v1 = {Con{Vd.Wasm.Operand.val{VBP.i64()}, vals} : List<&2, Vd.Wasm.Operand>}
      +s_mid = {Vd.Wasm.Stack{v1, poly, locs} : Vd.Wasm.Stack}
      +s_res = {Vd.Wasm.Stack{VBP.push_i64s(1n+List.length(&2, Ir.Bir.Expr, t), vals), poly, locs} : Vd.Wasm.Stack}
      +eh = VBP.valid_expr(c, locs, h, vals, poly, hctx, hh)
      +et = Equal.trans(Maybe<&2, Vd.Wasm.Stack>,
        Vd.Wasm.valid.go(WEP.WEP.spec_exprs(t), c, s_mid),
        Some{Vd.Wasm.Stack{VBP.push_i64s(List.length(&2, Ir.Bir.Expr, t), v1), poly, locs}},
        Some{s_res},
        VBP.valid_exprs(c, locs, t, v1, poly, hctx, ht),
        Equal.cong(List<&2, Vd.Wasm.Operand>, Maybe<&2, Vd.Wasm.Stack>,
          vs => Some{Vd.Wasm.Stack{vs, poly, locs}},
          VBP.push_i64s(List.length(&2, Ir.Bir.Expr, t), v1),
          VBP.push_i64s(1n+List.length(&2, Ir.Bir.Expr, t), vals),
          VBP.push_i64s_succ(List.length(&2, Ir.Bir.Expr, t), vals)))
      VBP.valid_go_seq(WEP.WEP.spec_expr(h), WEP.WEP.spec_exprs(t), c,
        Vd.Wasm.Stack{vals, poly, locs}, s_mid, Some{s_res}, eh, et)

# Statement step helpers
# ----------------------

def VBP.valid_local_set_i64(
  +c: Vd.Wasm.Ctx, +r: Nat, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hl: {VBP.is_local_i64(locs, r) == True{} : Bool}
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.local_set{U32.from_nat(r)}], c,
        Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}) ==
      Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +hat = VBP.local_i64_at(locs, r, hl)
  %Equal.sym(Maybe<&2, Vd.Wasm.Local>, Vd.Wasm.at(Vd.Wasm.Local, locs, U32.from_nat(r)),
    Some{Vd.Wasm.Local{True{}, VBP.i64()}}, hat) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.local_set.of(c, _, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, vals}, poly, locs}, U32.from_nat(r), False{}),
      e => Some{e}) ==
     Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  Equal.cong(List<&2, Vd.Wasm.Local>, Maybe<&2, Vd.Wasm.Stack>,
    ls => Some{Vd.Wasm.Stack{vals, poly, ls}},
    Vd.Wasm.put(Vd.Wasm.Local, locs, U32.from_nat(r), Vd.Wasm.Local{True{}, VBP.i64()}),
    locs, VBP.wasm_put_same(Vd.Wasm.Local, locs, U32.from_nat(r), Vd.Wasm.Local{True{}, VBP.i64()}, hat))

def VBP.valid_store64_tail(
  +c: Vd.Wasm.Ctx, +off: U32, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}],
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, Con{Vd.Wasm.Operand.val{VBP.i32()}, vals}}, poly, locs}) ==
      Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +s0 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, Con{Vd.Wasm.Operand.val{VBP.i32()}, vals}}, poly, locs} : Vd.Wasm.Stack}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem(c, 0), Some{Sx.Wasm.Addrtype.i32{}}, hmem) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.apply(c,
        Vd.Wasm.valid.memop.of(_, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at, VBP.i64()], []}),
        s0),
      e => Some{e}) ==
     Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>,
    Vd.Wasm.valid.memop.of(Some{Sx.Wasm.Addrtype.i32{}}, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at, VBP.i64()], []}),
    Some{Sx.Wasm.Functype{[VBP.i32(), VBP.i64()], []}},
    VBP.memop_of_some(Sx.Wasm.Addrtype.i32{}, 3, Em.Emit.u32_to_w64(off), 64n, at => Sx.Wasm.Functype{[at, VBP.i64()], []},
      VBP.is_align_3_64(), VBP.offset_u32_ok(off))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, s0), e => Some{e}) ==
     Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_store32_tail(
  +c: Vd.Wasm.Ctx, +off: U32, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}],
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, Con{Vd.Wasm.Operand.val{VBP.i32()}, vals}}, poly, locs}) ==
      Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +s0 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, Con{Vd.Wasm.Operand.val{VBP.i32()}, vals}}, poly, locs} : Vd.Wasm.Stack}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem(c, 0), Some{Sx.Wasm.Addrtype.i32{}}, hmem) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.apply(c,
        Vd.Wasm.valid.memop.of(_, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at, VBP.i64()], []}),
        s0),
      e => Some{e}) ==
     Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>,
    Vd.Wasm.valid.memop.of(Some{Sx.Wasm.Addrtype.i32{}}, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at, VBP.i64()], []}),
    Some{Sx.Wasm.Functype{[VBP.i32(), VBP.i64()], []}},
    VBP.memop_of_some(Sx.Wasm.Addrtype.i32{}, 2, Em.Emit.u32_to_w64(off), 32n, at => Sx.Wasm.Functype{[at, VBP.i64()], []},
      VBP.is_align_2_32(), VBP.offset_u32_ok(off))) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, Vd.Wasm.valid.apply(c, _, s0), e => Some{e}) ==
     Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_mem_copy_tail(
  +c: Vd.Wasm.Ctx, +vals: List<&2, Vd.Wasm.Operand>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hmem: {Vd.Wasm.valid.mem(c, 0) == Some{Sx.Wasm.Addrtype.i32{}} : Maybe<&2, Sx.Wasm.Addrtype>}
) -> {Vd.Wasm.valid.go([WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.memory_copy{0, 0}],
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, Con{Vd.Wasm.Operand.val{VBP.i32()}, Con{Vd.Wasm.Operand.val{VBP.i32()}, vals}}}, poly, locs}) ==
      Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +s1 = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i32()}, Con{Vd.Wasm.Operand.val{VBP.i32()}, Con{Vd.Wasm.Operand.val{VBP.i32()}, vals}}}, poly, locs} : Vd.Wasm.Stack}
  %Equal.sym(Maybe<&2, Sx.Wasm.Addrtype>, Vd.Wasm.valid.mem(c, 0), Some{Sx.Wasm.Addrtype.i32{}}, hmem) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.apply(c, Vd.Wasm.valid.memory_copy.of(_, _), s1),
      e => Some{e}) ==
     Some{Vd.Wasm.Stack{vals, poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_call_ref_tail.of(
  +c: Vd.Wasm.Ctx, +type_idx: U32, +k: Nat, +dst: Nat, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  mt: Maybe<&2, Sx.Wasm.Tabletype>,
  emt: {Vd.Wasm.valid.table(c, 0) == mt : Maybe<&2, Sx.Wasm.Tabletype>},
  htab: {VBP.is_table0_for.of(Vd.Wasm.Ctx.canon(c), mt, type_idx) == True{} : Bool},
  hft: {Vd.Wasm.valid.functype(c, type_idx) == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>},
  hl: {VBP.is_local_i64(locs, dst) == True{} : Bool}
) -> {Vd.Wasm.valid.go(
        [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.table_get{0}, Sx.Wasm.Instr.call_ref{type_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, VBP.push_i64s(k, [])}, poly, locs}) ==
      Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  match mt:
    case None{}:
      VBP.ft({Vd.Wasm.valid.go(
        [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.table_get{0}, Sx.Wasm.Instr.call_ref{type_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, VBP.push_i64s(k, [])}, poly, locs}) ==
        Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}, htab)
    case Some{Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i64{}, _, _, _}}:
      VBP.ft({Vd.Wasm.valid.go(
        [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.table_get{0}, Sx.Wasm.Instr.call_ref{type_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, VBP.push_i64s(k, [])}, poly, locs}) ==
        Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}, htab)
    case Some{Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i32{}, +lim, +nl, +ht}}:
      +rt = {Sx.Wasm.Valtype.ref{nl, ht} : Sx.Wasm.Valtype}
      +s_arg = {Vd.Wasm.Stack{VBP.push_i64s(k, []), poly, locs} : Vd.Wasm.Stack}
      +s_ref = {Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{rt}, VBP.push_i64s(k, [])}, poly, locs} : Vd.Wasm.Stack}
      +s_res = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs} : Vd.Wasm.Stack}
      +htg: {Vd.Wasm.valid.go([WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.table_get{0}],
               c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, VBP.push_i64s(k, [])}, poly, locs}) ==
             Some{s_ref} : Maybe<&2, Vd.Wasm.Stack>} =
        (%Equal.sym(Maybe<&2, Sx.Wasm.Tabletype>, Vd.Wasm.valid.table(c, 0),
           Some{Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i32{}, lim, nl, ht}}, emt) :
           {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
              Vd.Wasm.valid.apply(c,
                Maybe.map(&2, Sx.Wasm.Tabletype, Sx.Wasm.Functype,
                  +tt => Sx.Wasm.Functype{[Vd.Wasm.valid.addr(Vd.Wasm.valid.table.at(tt))], [Vd.Wasm.valid.table.rt(tt)]}, _),
                Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i32()}, VBP.push_i64s(k, [])}, poly, locs}),
              e => Some{e}) == Some{s_ref} : Maybe<&2, Vd.Wasm.Stack>};
         {==})
      +erev = Equal.trans(List<&2, Sx.Wasm.Valtype>,
        List.reverse(&2, Sx.Wasm.Valtype, List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k), [Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{type_idx}}])),
        Con{Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{type_idx}}, List.reverse(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k))},
        Con{Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{type_idx}}, EMP.EMP.repeat_i64(k)},
        WEP.WEP.rev_app(Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k), [Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{type_idx}}], []),
        Equal.cong(List<&2, Sx.Wasm.Valtype>, List<&2, Sx.Wasm.Valtype>,
          xs => Con{Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{type_idx}}, xs},
          List.reverse(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k)), EMP.EMP.repeat_i64(k), VBP.rev_repeat_i64(k)))
      +hcr: {Vd.Wasm.valid.go([Sx.Wasm.Instr.call_ref{type_idx}], c, s_ref) == Some{s_res} : Maybe<&2, Vd.Wasm.Stack>} =
        (%Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Vd.Wasm.valid.functype(c, type_idx),
           Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(k), [VBP.i64()]}}, hft) :
           {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
              Vd.Wasm.valid.apply(c, Vd.Wasm.valid.call_ref.of(type_idx, _), s_ref), e => Some{e}) ==
            Some{s_res} : Maybe<&2, Vd.Wasm.Stack>};
         %Equal.sym(List<&2, Sx.Wasm.Valtype>,
           List.reverse(&2, Sx.Wasm.Valtype, List.append(&2, Sx.Wasm.Valtype, EMP.EMP.repeat_i64(k), [Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{type_idx}}])),
           Con{Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{type_idx}}, EMP.EMP.repeat_i64(k)}, erev) :
           {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
              Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.pushes([VBP.i64()], b),
                Vd.Wasm.valid.pops.go(Vd.Wasm.Ctx.canon(c), _, s_ref)),
              e => Some{e}) == Some{s_res} : Maybe<&2, Vd.Wasm.Stack>};
         %Equal.sym(Bool, Vd.Wasm.valid.is_heap_sub(Vd.Wasm.Ctx.canon(c), ht, Sx.Wasm.Heaptype.idx{type_idx}), True{}, htab) :
           {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
              Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.pushes([VBP.i64()], b),
                Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
                  Vd.Wasm.valid.when(Vd.Wasm.Stack, True{} && _, s_arg),
                  r => Vd.Wasm.valid.pops.go(Vd.Wasm.Ctx.canon(c), EMP.EMP.repeat_i64(k), r))),
              e => Some{e}) == Some{s_res} : Maybe<&2, Vd.Wasm.Stack>};
         %Equal.sym(Maybe<&2, Vd.Wasm.Stack>,
           Vd.Wasm.valid.pops.go(Vd.Wasm.Ctx.canon(c), EMP.EMP.repeat_i64(k), s_arg),
           Some{Vd.Wasm.Stack{[], poly, locs}},
           VBP.pops_go_repeat_i64(Vd.Wasm.Ctx.canon(c), k, [], poly, locs)) :
           {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
              Maybe.map(&2, Vd.Wasm.Stack, Vd.Wasm.Stack, b => Vd.Wasm.valid.pushes([VBP.i64()], b), _),
              e => Some{e}) == Some{s_res} : Maybe<&2, Vd.Wasm.Stack>};
         {==})
      VBP.valid_go_seq([WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.table_get{0}],
        [Sx.Wasm.Instr.call_ref{type_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
        c, Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, VBP.push_i64s(k, [])}, poly, locs},
        s_ref, Some{Vd.Wasm.Stack{[], poly, locs}}, htg,
        VBP.valid_go_seq([Sx.Wasm.Instr.call_ref{type_idx}], [Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
          c, s_ref, s_res, Some{Vd.Wasm.Stack{[], poly, locs}}, hcr,
          VBP.valid_local_set_i64(c, dst, [], poly, locs, hl)))

def VBP.valid_return_i64(
  +c: Vd.Wasm.Ctx, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hret: {Vd.Wasm.Ctx.ret(c) == [VBP.i64()] : List<&2, Sx.Wasm.Valtype>}
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.return{}], c, Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs}) ==
      Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(List<&2, Sx.Wasm.Valtype>, Vd.Wasm.Ctx.ret(c), [VBP.i64()], hret) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.br(c, Some{_}, Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs}),
      e => Some{e}) ==
     Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_halt(
  +c: Vd.Wasm.Ctx, +status: U32, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hg3: {Vd.Wasm.valid.global(c, 3) == Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}} : Maybe<&2, Sx.Wasm.Globaltype>},
  hret: {Vd.Wasm.Ctx.ret(c) == [VBP.i64()] : List<&2, Sx.Wasm.Valtype>}
) -> {Vd.Wasm.valid.go(
        [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{status}}, Sx.Wasm.Instr.global_set{3},
         Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}, Sx.Wasm.Instr.return{}],
        c, Vd.Wasm.Stack{[], poly, locs}) ==
      Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +s1 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i32()}], poly, locs} : Vd.Wasm.Stack}
  %Equal.sym(Maybe<&2, Sx.Wasm.Globaltype>, Vd.Wasm.valid.global(c, 3), Some{Sx.Wasm.Globaltype{True{}, VBP.i32()}}, hg3) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.apply(c, Vd.Wasm.valid.global_set.of(_), s1),
      e => Vd.Wasm.valid.go([Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}, Sx.Wasm.Instr.return{}], c, e)) ==
     Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  VBP.valid_return_i64(c, poly, locs, hret)

def VBP.valid_br_empty(
  +c: Vd.Wasm.Ctx, +l: U32, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>,
  hl: {Vd.Wasm.valid.label(c, l) == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.br{l}], c, Vd.Wasm.Stack{[], poly, locs}) ==
      Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Vd.Wasm.valid.label(c, l), Some{Nil{}}, hl) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.br(c, _, Vd.Wasm.Stack{[], poly, locs}), e => Some{e}) ==
     Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_br_table_empty(
  +c: Vd.Wasm.Ctx, +ls: List<&2, U32>, +d: U32, +locs: List<&2, Vd.Wasm.Local>,
  hd: {Vd.Wasm.valid.label(c, d) == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>},
  hls: {Vd.Wasm.valid.is_br_labels(ls, c, 0n, Vd.Wasm.Stack{[], False{}, locs}) == True{} : Bool}
) -> {Vd.Wasm.valid.go([WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.br_table{ls, d}], c,
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], False{}, locs}) ==
      Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +s1 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i32()}], False{}, locs} : Vd.Wasm.Stack}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Vd.Wasm.valid.label(c, d), Some{Nil{}}, hd) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.br_table(c, ls, _, s1), e => Some{e}) ==
     Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Bool, Vd.Wasm.valid.is_br_labels(ls, c, 0n, Vd.Wasm.Stack{[], False{}, locs}), True{}, hls) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.if(_, u => Vd.Wasm.valid.br(c, Some{Nil{}}, Vd.Wasm.Stack{[], False{}, locs})), e => Some{e}) ==
     Some{Vd.Wasm.Stack{[], True{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_block_empty(
  +c: Vd.Wasm.Ctx, +body: List<&2, Sx.Wasm.Instr>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>, +pb: Bool,
  hb: {Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.label(c, []), Vd.Wasm.Stack{[], False{}, locs}) ==
       Some{Vd.Wasm.Stack{[], pb, locs}} : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, body}], c, Vd.Wasm.Stack{[], poly, locs}) ==
      Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +d = Vd.Wasm.Ctx.label(c, [])
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go(body, d, Vd.Wasm.Stack{[], False{}, locs}),
    Some{Vd.Wasm.Stack{[], pb, locs}}, hb) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(d, _, []), u => Some{Vd.Wasm.Stack{[], poly, locs}}) ==
     Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_loop_empty(
  +c: Vd.Wasm.Ctx, +body: List<&2, Sx.Wasm.Instr>, +poly: Bool, +locs: List<&2, Vd.Wasm.Local>, +pb: Bool,
  hb: {Vd.Wasm.valid.go(body, Vd.Wasm.Ctx.label(c, []), Vd.Wasm.Stack{[], False{}, locs}) ==
       Some{Vd.Wasm.Stack{[], pb, locs}} : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{}, body}], c, Vd.Wasm.Stack{[], poly, locs}) ==
      Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +d = Vd.Wasm.Ctx.label(c, [])
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go(body, d, Vd.Wasm.Stack{[], False{}, locs}),
    Some{Vd.Wasm.Stack{[], pb, locs}}, hb) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(d, _, []), u => Some{Vd.Wasm.Stack{[], poly, locs}}) ==
     Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.valid_if_empty(
  +c: Vd.Wasm.Ctx, +yes: List<&2, Sx.Wasm.Instr>, +no: List<&2, Sx.Wasm.Instr>,
  +poly: Bool, +locs: List<&2, Vd.Wasm.Local>, +py: Bool, +pn: Bool,
  hy: {Vd.Wasm.valid.go(yes, Vd.Wasm.Ctx.label(c, []), Vd.Wasm.Stack{[], False{}, locs}) ==
       Some{Vd.Wasm.Stack{[], py, locs}} : Maybe<&2, Vd.Wasm.Stack>},
  hn: {Vd.Wasm.valid.go(no, Vd.Wasm.Ctx.label(c, []), Vd.Wasm.Stack{[], False{}, locs}) ==
       Some{Vd.Wasm.Stack{[], pn, locs}} : Maybe<&2, Vd.Wasm.Stack>}
) -> {Vd.Wasm.valid.go([WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, yes, no}],
        c, Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs}) ==
      Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +d = Vd.Wasm.Ctx.label(c, [])
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go(yes, d, Vd.Wasm.Stack{[], False{}, locs}),
    Some{Vd.Wasm.Stack{[], py, locs}}, hy) :
    {Vd.Wasm.valid.if(Vd.Wasm.valid.is_end(d, _, []) && Vd.Wasm.valid.is_end(d, Vd.Wasm.valid.go(no, d, Vd.Wasm.Stack{[], False{}, locs}), []),
      u => Some{Vd.Wasm.Stack{[], poly, locs}}) ==
     Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  %Equal.sym(Maybe<&2, Vd.Wasm.Stack>,
    Vd.Wasm.valid.go(no, d, Vd.Wasm.Stack{[], False{}, locs}),
    Some{Vd.Wasm.Stack{[], pn, locs}}, hn) :
    {Vd.Wasm.valid.if(True{} && Vd.Wasm.valid.is_end(d, _, []),
      u => Some{Vd.Wasm.Stack{[], poly, locs}}) ==
     Some{Vd.Wasm.Stack{[], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

def VBP.label_while_1(c: Vd.Wasm.Ctx) ->
  {Vd.Wasm.valid.label(Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), 1) == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}:
  match c:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def VBP.label_while_0(c: Vd.Wasm.Ctx) ->
  {Vd.Wasm.valid.label(Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), 0) == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>}:
  match c:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def VBP.valid_while_cond_tail(
  +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>
) -> {Vd.Wasm.valid.go([Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.br_if{1}],
        Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []),
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], False{}, locs}) ==
      Some{Vd.Wasm.Stack{[], False{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}:
  +d = Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), [])
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Valtype>>, Vd.Wasm.valid.label(d, 1), Some{Nil{}}, VBP.label_while_1(c)) :
    {Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.br_if(d, _, Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i32()}], False{}, locs}),
      e => Some{e}) ==
     Some{Vd.Wasm.Stack{[], False{}, locs}} : Maybe<&2, Vd.Wasm.Stack>}
  {==}

# Combined mode for mutual structural induction on Bir.Stmt (regular stmt vs switch arms)
type VBP.StmtMode is Data:
  VBP.StmtMode.stmt{poly: Bool}
  VBP.StmtMode.arms{n: Nat, inner: List<&2, Sx.Wasm.Instr>}

def VBP.mode_arity(m: VBP.StmtMode) -> Maybe<&2, Nat>:
  match m:
    case VBP.StmtMode.stmt{_}:
      None{}
    case VBP.StmtMode.arms{n, _}:
      Some{n}

def VBP.mode_inner(m: VBP.StmtMode) -> Maybe<&2, List<&2, Sx.Wasm.Instr>>:
  match m:
    case VBP.StmtMode.stmt{_}:
      None{}
    case VBP.StmtMode.arms{_, inner}:
      Some{inner}

def VBP.mode_poly(m: VBP.StmtMode) -> Bool:
  match m:
    case VBP.StmtMode.stmt{p}:
      p
    case VBP.StmtMode.arms{_, _}:
      False{}

def VBP.mode_pre(m: VBP.StmtMode, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>) -> Type:
  match m:
    case VBP.StmtMode.stmt{_}:
      Unit
    case VBP.StmtMode.arms{n, inner}:
      Sigma<Bool, pi => {Vd.Wasm.valid.go(inner, VBP.push_empty_labels(n, c), Vd.Wasm.Stack{[], False{}, locs}) ==
        Some{Vd.Wasm.Stack{[], pi, locs}} : Maybe<&2, Vd.Wasm.Stack>}>

def VBP.mode_post(s: Ir.Bir.Stmt, m: VBP.StmtMode, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>) -> Type:
  Sigma<Bool, p2 => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(s, VBP.mode_inner(m)), c,
    Vd.Wasm.Stack{[], VBP.mode_poly(m), locs}) ==
    Some{Vd.Wasm.Stack{[], p2, locs}} : Maybe<&2, Vd.Wasm.Stack>}>

# Destructuring helpers for Sigma<Bool, ...> results (no match on computed values)
def VBP.valid_stmt_seq.of2(
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, +poly: Bool, +p1: Bool,
  ea: {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(a, None{}), c, Vd.Wasm.Stack{[], poly, locs}) ==
        Some{Vd.Wasm.Stack{[], p1, locs}} : Maybe<&2, Vd.Wasm.Stack>},
  rb: Sigma<Bool, p2 => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(b, None{}), c, Vd.Wasm.Stack{[], p1, locs}) ==
        Some{Vd.Wasm.Stack{[], p2, locs}} : Maybe<&2, Vd.Wasm.Stack>}>
) -> Sigma<Bool, p2 => {Vd.Wasm.valid.go(WEP.WEP.ic(WEP.WEP.spec_stmt.go(a, None{}), WEP.WEP.spec_stmt.go(b, None{})), c, Vd.Wasm.Stack{[], poly, locs}) ==
      Some{Vd.Wasm.Stack{[], p2, locs}} : Maybe<&2, Vd.Wasm.Stack>}>:
  match rb:
    case Tuple{+p2, eb}:
      Tuple{p2, VBP.valid_go_seq(WEP.WEP.spec_stmt.go(a, None{}), WEP.WEP.spec_stmt.go(b, None{}),
        c, Vd.Wasm.Stack{[], poly, locs}, Vd.Wasm.Stack{[], p1, locs}, Some{Vd.Wasm.Stack{[], p2, locs}}, ea, eb)}

def VBP.valid_stmt_seq.of(
  +a: Ir.Bir.Stmt, +b: Ir.Bir.Stmt, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, +poly: Bool,
  ra: Sigma<Bool, p1 => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(a, None{}), c, Vd.Wasm.Stack{[], poly, locs}) ==
        Some{Vd.Wasm.Stack{[], p1, locs}} : Maybe<&2, Vd.Wasm.Stack>}>,
  fb: @+p1: Bool -> Sigma<Bool, p2 => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(b, None{}), c, Vd.Wasm.Stack{[], p1, locs}) ==
        Some{Vd.Wasm.Stack{[], p2, locs}} : Maybe<&2, Vd.Wasm.Stack>}>
) -> Sigma<Bool, p2 => {Vd.Wasm.valid.go(WEP.WEP.ic(WEP.WEP.spec_stmt.go(a, None{}), WEP.WEP.spec_stmt.go(b, None{})), c, Vd.Wasm.Stack{[], poly, locs}) ==
      Some{Vd.Wasm.Stack{[], p2, locs}} : Maybe<&2, Vd.Wasm.Stack>}>:
  match ra:
    case Tuple{+p1, ea}:
      VBP.valid_stmt_seq.of2(a, b, c, locs, poly, p1, ea, fb(p1))

def VBP.valid_stmt_if.of(
  +cond: Ir.Bir.Expr, +yes: Ir.Bir.Stmt, +no: Ir.Bir.Stmt, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, +poly: Bool,
  econd: {Vd.Wasm.valid.go(WEP.WEP.spec_expr(cond), c, Vd.Wasm.Stack{[], poly, locs}) ==
          Some{Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs}} : Maybe<&2, Vd.Wasm.Stack>},
  ry: Sigma<Bool, py => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(yes, None{}), Vd.Wasm.Ctx.label(c, []), Vd.Wasm.Stack{[], False{}, locs}) ==
        Some{Vd.Wasm.Stack{[], py, locs}} : Maybe<&2, Vd.Wasm.Stack>}>,
  rn: Sigma<Bool, pn => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(no, None{}), Vd.Wasm.Ctx.label(c, []), Vd.Wasm.Stack{[], False{}, locs}) ==
        Some{Vd.Wasm.Stack{[], pn, locs}} : Maybe<&2, Vd.Wasm.Stack>}>
) -> VBP.mode_post(Ir.Bir.Stmt.if{cond, yes, no}, VBP.StmtMode.stmt{poly}, c, locs):
  match ry rn:
    case Tuple{+py, ey} Tuple{+pn, en}:
      Tuple{poly, VBP.valid_go_seq(WEP.WEP.spec_expr(cond),
        [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt.go(yes, None{}), WEP.WEP.spec_stmt.go(no, None{})}],
        c, Vd.Wasm.Stack{[], poly, locs},
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs},
        Some{Vd.Wasm.Stack{[], poly, locs}},
        econd,
        VBP.valid_if_empty(c, WEP.WEP.spec_stmt.go(yes, None{}), WEP.WEP.spec_stmt.go(no, None{}), poly, locs, py, pn, ey, en))}

def VBP.valid_stmt_while.of(
  +cond: Ir.Bir.Expr, +body: Ir.Bir.Stmt, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, +poly: Bool,
  econd: {Vd.Wasm.valid.go(WEP.WEP.spec_expr(cond), Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Vd.Wasm.Stack{[], False{}, locs}) ==
          Some{Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], False{}, locs}} : Maybe<&2, Vd.Wasm.Stack>},
  rb: Sigma<Bool, pb => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(body, None{}), Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Vd.Wasm.Stack{[], False{}, locs}) ==
        Some{Vd.Wasm.Stack{[], pb, locs}} : Maybe<&2, Vd.Wasm.Stack>}>
) -> VBP.mode_post(Ir.Bir.Stmt.while{cond, body}, VBP.StmtMode.stmt{poly}, c, locs):
  match rb:
    case Tuple{+pb, eb}:
      +d1 = Vd.Wasm.Ctx.label(c, [])
      +d2 = Vd.Wasm.Ctx.label(d1, [])
      +e_lp_body = VBP.valid_go_seq(WEP.WEP.spec_expr(cond),
        WEP.WEP.ic([Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.br_if{1}],
          WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}])),
        d2, Vd.Wasm.Stack{[], False{}, locs},
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], False{}, locs},
        Some{Vd.Wasm.Stack{[], True{}, locs}},
        econd,
        VBP.valid_go_seq([Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.br_if{1}],
          WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}]),
          d2, Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], False{}, locs},
          Vd.Wasm.Stack{[], False{}, locs},
          Some{Vd.Wasm.Stack{[], True{}, locs}},
          VBP.valid_while_cond_tail(c, locs),
          VBP.valid_go_seq(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}],
            d2, Vd.Wasm.Stack{[], False{}, locs},
            Vd.Wasm.Stack{[], pb, locs},
            Some{Vd.Wasm.Stack{[], True{}, locs}},
            eb, VBP.valid_br_empty(d2, 0, pb, locs, VBP.label_while_0(c)))))
      +e_lp = VBP.valid_loop_empty(d1,
        WEP.WEP.ic(WEP.WEP.spec_expr(cond), WEP.WEP.ic([Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.br_if{1}],
          WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}]))),
        False{}, locs, True{}, e_lp_body)
      Tuple{poly, VBP.valid_block_empty(c,
        [Sx.Wasm.Instr.loop{Sx.Wasm.Blocktype.empty{},
          WEP.WEP.ic(WEP.WEP.spec_expr(cond), WEP.WEP.ic([Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.br_if{1}],
            WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}])))}],
        poly, locs, False{}, e_lp)}

def VBP.valid_stmt_switch.of(
  +scrut: Ir.Bir.Expr, +arms: Ir.Bir.Stmt, +count: U32, +fallback: Ir.Bir.Stmt,
  +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, +poly: Bool,
  ra: Sigma<Bool, pa => {Vd.Wasm.valid.go(
        WEP.WEP.spec_stmt.go(arms, Some{WEP.WEP.ic(WEP.WEP.spec_expr(scrut), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.br_table{WEP.WEP.u32_range(U32.to_nat(count), 0), count}])}),
        Vd.Wasm.Ctx.label(Vd.Wasm.Ctx.label(c, []), []), Vd.Wasm.Stack{[], False{}, locs}) ==
        Some{Vd.Wasm.Stack{[], pa, locs}} : Maybe<&2, Vd.Wasm.Stack>}>,
  rfb: Sigma<Bool, pfb => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(fallback, None{}), Vd.Wasm.Ctx.label(c, []), Vd.Wasm.Stack{[], False{}, locs}) ==
        Some{Vd.Wasm.Stack{[], pfb, locs}} : Maybe<&2, Vd.Wasm.Stack>}>
) -> VBP.mode_post(Ir.Bir.Stmt.switch{scrut, arms, count, fallback}, VBP.StmtMode.stmt{poly}, c, locs):
  match ra rfb:
    case Tuple{+pa, ea} Tuple{+pfb, efb}:
      +c1 = Vd.Wasm.Ctx.label(c, [])
      +inner0 = WEP.WEP.ic(WEP.WEP.spec_expr(scrut), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.br_table{WEP.WEP.u32_range(U32.to_nat(count), 0), count}])
      +inner_f = WEP.WEP.spec_stmt.go(arms, Some{inner0})
      +e_out = VBP.valid_go_seq([Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner_f}],
        WEP.WEP.spec_stmt.go(fallback, None{}),
        c1, Vd.Wasm.Stack{[], False{}, locs}, Vd.Wasm.Stack{[], False{}, locs},
        Some{Vd.Wasm.Stack{[], pfb, locs}},
        VBP.valid_block_empty(c1, inner_f, False{}, locs, pa, ea), efb)
      Tuple{poly, VBP.valid_block_empty(c,
        WEP.WEP.ic([Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner_f}], WEP.WEP.spec_stmt.go(fallback, None{})),
        poly, locs, pfb, e_out)}

def VBP.valid_stmt_arm.of(
  +body: Ir.Bir.Stmt, +exit_depth: U32, +mp: Nat, +inner: List<&2, Sx.Wasm.Instr>,
  +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>,
  hex: {Vd.Wasm.valid.label(VBP.push_empty_labels(mp, c), exit_depth) == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Valtype>>},
  hpre: Sigma<Bool, pi => {Vd.Wasm.valid.go(inner, Vd.Wasm.Ctx.label(VBP.push_empty_labels(mp, c), []), Vd.Wasm.Stack{[], False{}, locs}) ==
        Some{Vd.Wasm.Stack{[], pi, locs}} : Maybe<&2, Vd.Wasm.Stack>}>,
  rb: Sigma<Bool, pb => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt.go(body, None{}), VBP.push_empty_labels(mp, c), Vd.Wasm.Stack{[], False{}, locs}) ==
        Some{Vd.Wasm.Stack{[], pb, locs}} : Maybe<&2, Vd.Wasm.Stack>}>
) -> Sigma<Bool, p2 => {Vd.Wasm.valid.go(
        WEP.WEP.ic([Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner}],
          WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}])),
        VBP.push_empty_labels(mp, c), Vd.Wasm.Stack{[], False{}, locs}) ==
      Some{Vd.Wasm.Stack{[], p2, locs}} : Maybe<&2, Vd.Wasm.Stack>}>:
  match hpre rb:
    case Tuple{+pi, ein} Tuple{+pb, eb}:
      +cm = VBP.push_empty_labels(mp, c)
      +e_step = VBP.valid_go_seq([Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner}],
        WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}]),
        cm, Vd.Wasm.Stack{[], False{}, locs}, Vd.Wasm.Stack{[], False{}, locs},
        Some{Vd.Wasm.Stack{[], True{}, locs}},
        VBP.valid_block_empty(cm, inner, False{}, locs, pi, ein),
        VBP.valid_go_seq(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}],
          cm, Vd.Wasm.Stack{[], False{}, locs}, Vd.Wasm.Stack{[], pb, locs},
          Some{Vd.Wasm.Stack{[], True{}, locs}},
          eb, VBP.valid_br_empty(cm, exit_depth, pb, locs, hex)))
      Tuple{True{}, e_step}

# Core structural induction for Bir.Stmt validation (handles all 14 constructors!)
def VBP.valid_stmt.core(
  s: Ir.Bir.Stmt, m: VBP.StmtMode, +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>,
  +hctx: {VBP.is_bir_ctx(c) == True{} : Bool},
  +hwf: {VBP.stmt_wf.go(s, VBP.mode_arity(m), c, locs) == True{} : Bool},
  hpre: VBP.mode_pre(m, c, locs)
) -> VBP.mode_post(s, m, c, locs):
  match s m:
    case Ir.Bir.Stmt.nop{} VBP.StmtMode.stmt{poly}:
      Tuple{poly, {==}}
    case Ir.Bir.Stmt.nop{} VBP.StmtMode.arms{0n, _}:
      hpre
    case Ir.Bir.Stmt.nop{} VBP.StmtMode.arms{1n+k, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.nop{}, VBP.StmtMode.arms{1n+k, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.seq{+a, +b} VBP.StmtMode.stmt{+poly}:
      +ha = VBP.and_l(VBP.stmt_wf.go(a, None{}, c, locs), VBP.stmt_wf.go(b, None{}, c, locs), hwf)
      +hb = VBP.and_r(VBP.stmt_wf.go(a, None{}, c, locs), VBP.stmt_wf.go(b, None{}, c, locs), hwf)
      VBP.valid_stmt_seq.of(a, b, c, locs, poly,
        VBP.valid_stmt.core(a, VBP.StmtMode.stmt{poly}, c, locs, hctx, ha, Unit{}),
        +p1 => VBP.valid_stmt.core(b, VBP.StmtMode.stmt{p1}, c, locs, hctx, hb, Unit{}))
    case Ir.Bir.Stmt.seq{a, b} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.seq{a, b}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.set{+r, +val} VBP.StmtMode.stmt{+poly}:
      +hv = VBP.and_l(VBP.expr_wf(locs, val), VBP.is_local_i64(locs, r), hwf)
      +hr = VBP.and_r(VBP.expr_wf(locs, val), VBP.is_local_i64(locs, r), hwf)
      Tuple{poly, VBP.valid_go_seq(WEP.WEP.spec_expr(val), [Sx.Wasm.Instr.local_set{U32.from_nat(r)}],
        c, Vd.Wasm.Stack{[], poly, locs},
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs},
        Some{Vd.Wasm.Stack{[], poly, locs}},
        VBP.valid_expr(c, locs, val, [], poly, hctx, hv),
        VBP.valid_local_set_i64(c, r, [], poly, locs, hr))}
    case Ir.Bir.Stmt.set{r, val} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.set{r, val}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.store64{+addr, +off, +val} VBP.StmtMode.stmt{+poly}:
      +ha = VBP.and_l(VBP.expr_wf(locs, addr), VBP.expr_wf(locs, val), hwf)
      +hv = VBP.and_r(VBP.expr_wf(locs, addr), VBP.expr_wf(locs, val), hwf)
      +st = {[Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      +s1 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs} : Vd.Wasm.Stack}
      +s2 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i32()}], poly, locs} : Vd.Wasm.Stack}
      +s3 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}, Vd.Wasm.Operand.val{VBP.i32()}], poly, locs} : Vd.Wasm.Stack}
      Tuple{poly, VBP.valid_go_seq(WEP.WEP.spec_expr(addr),
        WEP.WEP.ic([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(val), st)),
        c, Vd.Wasm.Stack{[], poly, locs}, s1, Some{Vd.Wasm.Stack{[], poly, locs}},
        VBP.valid_expr(c, locs, addr, [], poly, hctx, ha),
        VBP.valid_go_seq([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(val), st),
          c, s1, s2, Some{Vd.Wasm.Stack{[], poly, locs}}, {==},
          VBP.valid_go_seq(WEP.WEP.spec_expr(val), st,
            c, s2, s3, Some{Vd.Wasm.Stack{[], poly, locs}},
            VBP.valid_expr(c, locs, val, [Vd.Wasm.Operand.val{VBP.i32()}], poly, hctx, hv),
            VBP.valid_store64_tail(c, off, [], poly, locs, VBP.bir_ctx_mem(c, hctx)))))}
    case Ir.Bir.Stmt.store64{addr, off, val} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.store64{addr, off, val}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.store32{+addr, +off, +val} VBP.StmtMode.stmt{+poly}:
      +ha = VBP.and_l(VBP.expr_wf(locs, addr), VBP.expr_wf(locs, val), hwf)
      +hv = VBP.and_r(VBP.expr_wf(locs, addr), VBP.expr_wf(locs, val), hwf)
      +st = {[Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(off)}}] : List<&2, Sx.Wasm.Instr>}
      +s1 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs} : Vd.Wasm.Stack}
      +s2 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i32()}], poly, locs} : Vd.Wasm.Stack}
      +s3 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}, Vd.Wasm.Operand.val{VBP.i32()}], poly, locs} : Vd.Wasm.Stack}
      Tuple{poly, VBP.valid_go_seq(WEP.WEP.spec_expr(addr),
        WEP.WEP.ic([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(val), st)),
        c, Vd.Wasm.Stack{[], poly, locs}, s1, Some{Vd.Wasm.Stack{[], poly, locs}},
        VBP.valid_expr(c, locs, addr, [], poly, hctx, ha),
        VBP.valid_go_seq([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(val), st),
          c, s1, s2, Some{Vd.Wasm.Stack{[], poly, locs}}, {==},
          VBP.valid_go_seq(WEP.WEP.spec_expr(val), st,
            c, s2, s3, Some{Vd.Wasm.Stack{[], poly, locs}},
            VBP.valid_expr(c, locs, val, [Vd.Wasm.Operand.val{VBP.i32()}], poly, hctx, hv),
            VBP.valid_store32_tail(c, off, [], poly, locs, VBP.bir_ctx_mem(c, hctx)))))}
    case Ir.Bir.Stmt.store32{addr, off, val} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.store32{addr, off, val}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.mem_copy{+dst, +src, +len} VBP.StmtMode.stmt{+poly}:
      +hd = VBP.and_l(VBP.expr_wf(locs, dst), VBP.expr_wf(locs, src) && VBP.expr_wf(locs, len), hwf)
      +hsl = VBP.and_r(VBP.expr_wf(locs, dst), VBP.expr_wf(locs, src) && VBP.expr_wf(locs, len), hwf)
      +hs = VBP.and_l(VBP.expr_wf(locs, src), VBP.expr_wf(locs, len), hsl)
      +hl = VBP.and_r(VBP.expr_wf(locs, src), VBP.expr_wf(locs, len), hsl)
      +mc = {[WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.memory_copy{0, 0}] : List<&2, Sx.Wasm.Instr>}
      +s1 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs} : Vd.Wasm.Stack}
      +s2 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i32()}], poly, locs} : Vd.Wasm.Stack}
      +s3 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}, Vd.Wasm.Operand.val{VBP.i32()}], poly, locs} : Vd.Wasm.Stack}
      +s4 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i32()}, Vd.Wasm.Operand.val{VBP.i32()}], poly, locs} : Vd.Wasm.Stack}
      +s5 = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}, Vd.Wasm.Operand.val{VBP.i32()}, Vd.Wasm.Operand.val{VBP.i32()}], poly, locs} : Vd.Wasm.Stack}
      Tuple{poly, VBP.valid_go_seq(WEP.WEP.spec_expr(dst),
        WEP.WEP.ic([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(src), WEP.WEP.ic([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(len), mc)))),
        c, Vd.Wasm.Stack{[], poly, locs}, s1, Some{Vd.Wasm.Stack{[], poly, locs}},
        VBP.valid_expr(c, locs, dst, [], poly, hctx, hd),
        VBP.valid_go_seq([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(src), WEP.WEP.ic([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(len), mc))),
          c, s1, s2, Some{Vd.Wasm.Stack{[], poly, locs}}, {==},
          VBP.valid_go_seq(WEP.WEP.spec_expr(src), WEP.WEP.ic([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(len), mc)),
            c, s2, s3, Some{Vd.Wasm.Stack{[], poly, locs}},
            VBP.valid_expr(c, locs, src, [Vd.Wasm.Operand.val{VBP.i32()}], poly, hctx, hs),
            VBP.valid_go_seq([WEP.WEP.i32_wrap_i64()], WEP.WEP.ic(WEP.WEP.spec_expr(len), mc),
              c, s3, s4, Some{Vd.Wasm.Stack{[], poly, locs}}, {==},
              VBP.valid_go_seq(WEP.WEP.spec_expr(len), mc,
                c, s4, s5, Some{Vd.Wasm.Stack{[], poly, locs}},
                VBP.valid_expr(c, locs, len, [Vd.Wasm.Operand.val{VBP.i32()}, Vd.Wasm.Operand.val{VBP.i32()}], poly, hctx, hl),
                VBP.valid_mem_copy_tail(c, [], poly, locs, VBP.bir_ctx_mem(c, hctx)))))))}
    case Ir.Bir.Stmt.mem_copy{dst, src, len} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.mem_copy{dst, src, len}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.if{+cond, +yes, +no} VBP.StmtMode.stmt{+poly}:
      +d = Vd.Wasm.Ctx.label(c, [])
      +hc = VBP.and_l(VBP.expr_wf(locs, cond), VBP.stmt_wf.go(yes, None{}, d, locs) && VBP.stmt_wf.go(no, None{}, d, locs), hwf)
      +hyn = VBP.and_r(VBP.expr_wf(locs, cond), VBP.stmt_wf.go(yes, None{}, d, locs) && VBP.stmt_wf.go(no, None{}, d, locs), hwf)
      +hy = VBP.and_l(VBP.stmt_wf.go(yes, None{}, d, locs), VBP.stmt_wf.go(no, None{}, d, locs), hyn)
      +hn = VBP.and_r(VBP.stmt_wf.go(yes, None{}, d, locs), VBP.stmt_wf.go(no, None{}, d, locs), hyn)
      +hd = VBP.bir_ctx_label(c, [], hctx)
      VBP.valid_stmt_if.of(cond, yes, no, c, locs, poly,
        VBP.valid_expr(c, locs, cond, [], poly, hctx, hc),
        VBP.valid_stmt.core(yes, VBP.StmtMode.stmt{False{}}, d, locs, hd, hy, Unit{}),
        VBP.valid_stmt.core(no, VBP.StmtMode.stmt{False{}}, d, locs, hd, hn, Unit{}))
    case Ir.Bir.Stmt.if{cond, yes, no} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.if{cond, yes, no}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.while{+cond, +body} VBP.StmtMode.stmt{+poly}:
      +d1 = Vd.Wasm.Ctx.label(c, [])
      +d2 = Vd.Wasm.Ctx.label(d1, [])
      +hc = VBP.and_l(VBP.expr_wf(locs, cond), VBP.stmt_wf.go(body, None{}, d2, locs), hwf)
      +hb = VBP.and_r(VBP.expr_wf(locs, cond), VBP.stmt_wf.go(body, None{}, d2, locs), hwf)
      +hd2 = VBP.bir_ctx_label(d1, [], VBP.bir_ctx_label(c, [], hctx))
      VBP.valid_stmt_while.of(cond, body, c, locs, poly,
        VBP.valid_expr(d2, locs, cond, [], False{}, hd2, hc),
        VBP.valid_stmt.core(body, VBP.StmtMode.stmt{False{}}, d2, locs, hd2, hb, Unit{}))
    case Ir.Bir.Stmt.while{cond, body} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.while{cond, body}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.switch{+scrut, +arms, +count, +fallback} VBP.StmtMode.stmt{+poly}:
      +n = U32.to_nat(count)
      +c1 = Vd.Wasm.Ctx.label(c, [])
      +c2 = Vd.Wasm.Ctx.label(c1, [])
      +cn = VBP.push_empty_labels(n, c2)
      +hc1 = VBP.bir_ctx_label(c, [], hctx)
      +hc2 = VBP.bir_ctx_label(c1, [], hc1)
      +hcn = VBP.bir_ctx_push_labels(n, c2, hc2)
      +r1 = VBP.is_label_empty(Vd.Wasm.valid.label(cn, count)) &&
        (Vd.Wasm.valid.is_br_labels(WEP.WEP.u32_range(n, 0), cn, 0n, Vd.Wasm.Stack{[], False{}, locs}) &&
        (VBP.stmt_wf.go(arms, Some{n}, c2, locs) &&
        VBP.stmt_wf.go(fallback, None{}, c1, locs)))
      +hsc = VBP.and_l(VBP.expr_wf(locs, scrut), r1, hwf)
      +h1 = VBP.and_r(VBP.expr_wf(locs, scrut), r1, hwf)
      +r2 = Vd.Wasm.valid.is_br_labels(WEP.WEP.u32_range(n, 0), cn, 0n, Vd.Wasm.Stack{[], False{}, locs}) &&
        (VBP.stmt_wf.go(arms, Some{n}, c2, locs) &&
        VBP.stmt_wf.go(fallback, None{}, c1, locs))
      +hdef = VBP.label_empty_eq(Vd.Wasm.valid.label(cn, count), VBP.and_l(VBP.is_label_empty(Vd.Wasm.valid.label(cn, count)), r2, h1))
      +h2 = VBP.and_r(VBP.is_label_empty(Vd.Wasm.valid.label(cn, count)), r2, h1)
      +r3 = VBP.stmt_wf.go(arms, Some{n}, c2, locs) && VBP.stmt_wf.go(fallback, None{}, c1, locs)
      +hls = VBP.and_l(Vd.Wasm.valid.is_br_labels(WEP.WEP.u32_range(n, 0), cn, 0n, Vd.Wasm.Stack{[], False{}, locs}), r3, h2)
      +h3 = VBP.and_r(Vd.Wasm.valid.is_br_labels(WEP.WEP.u32_range(n, 0), cn, 0n, Vd.Wasm.Stack{[], False{}, locs}), r3, h2)
      +har = VBP.and_l(VBP.stmt_wf.go(arms, Some{n}, c2, locs), VBP.stmt_wf.go(fallback, None{}, c1, locs), h3)
      +hfb = VBP.and_r(VBP.stmt_wf.go(arms, Some{n}, c2, locs), VBP.stmt_wf.go(fallback, None{}, c1, locs), h3)
      +inner0 = WEP.WEP.ic(WEP.WEP.spec_expr(scrut), [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.br_table{WEP.WEP.u32_range(n, 0), count}])
      +e_in0 = VBP.valid_go_seq(WEP.WEP.spec_expr(scrut),
        [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.br_table{WEP.WEP.u32_range(n, 0), count}],
        cn, Vd.Wasm.Stack{[], False{}, locs},
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], False{}, locs},
        Some{Vd.Wasm.Stack{[], True{}, locs}},
        VBP.valid_expr(cn, locs, scrut, [], False{}, hcn, hsc),
        VBP.valid_br_table_empty(cn, WEP.WEP.u32_range(n, 0), count, locs, hdef, hls))
      VBP.valid_stmt_switch.of(scrut, arms, count, fallback, c, locs, poly,
        VBP.valid_stmt.core(arms, VBP.StmtMode.arms{n, inner0}, c2, locs, hc2, har, Tuple{True{}, e_in0}),
        VBP.valid_stmt.core(fallback, VBP.StmtMode.stmt{False{}}, c1, locs, hc1, hfb, Unit{}))
    case Ir.Bir.Stmt.switch{scrut, arms, count, fallback} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.switch{scrut, arms, count, fallback}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.arm{body, next, exit_depth} VBP.StmtMode.stmt{poly}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.arm{body, next, exit_depth}, VBP.StmtMode.stmt{poly}, c, locs), hwf)
    case Ir.Bir.Stmt.arm{body, next, exit_depth} VBP.StmtMode.arms{0n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.arm{body, next, exit_depth}, VBP.StmtMode.arms{0n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.arm{+body, +next, +exit_depth} VBP.StmtMode.arms{1n+(+mp), +inner}:
      +cm = VBP.push_empty_labels(mp, c)
      +hcm = VBP.bir_ctx_push_labels(mp, c, hctx)
      +hb = VBP.and_l(VBP.stmt_wf.go(body, None{}, cm, locs),
        VBP.is_label_empty(Vd.Wasm.valid.label(cm, exit_depth)) && VBP.stmt_wf.go(next, Some{mp}, c, locs), hwf)
      +h1 = VBP.and_r(VBP.stmt_wf.go(body, None{}, cm, locs),
        VBP.is_label_empty(Vd.Wasm.valid.label(cm, exit_depth)) && VBP.stmt_wf.go(next, Some{mp}, c, locs), hwf)
      +hex = VBP.label_empty_eq(Vd.Wasm.valid.label(cm, exit_depth),
        VBP.and_l(VBP.is_label_empty(Vd.Wasm.valid.label(cm, exit_depth)), VBP.stmt_wf.go(next, Some{mp}, c, locs), h1))
      +hn = VBP.and_r(VBP.is_label_empty(Vd.Wasm.valid.label(cm, exit_depth)), VBP.stmt_wf.go(next, Some{mp}, c, locs), h1)
      +step = WEP.WEP.ic([Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, inner}],
        WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}]))
      VBP.valid_stmt.core(next, VBP.StmtMode.arms{mp, step}, c, locs, hctx, hn,
        VBP.valid_stmt_arm.of(body, exit_depth, mp, inner, c, locs, hex, hpre,
          VBP.valid_stmt.core(body, VBP.StmtMode.stmt{False{}}, cm, locs, hcm, hb, Unit{})))
    case Ir.Bir.Stmt.call{+fn_idx, +args, +dst} VBP.StmtMode.stmt{+poly}:
      +k = List.length(&2, Ir.Bir.Expr, args)
      +hargs = VBP.and_l(VBP.exprs_wf(locs, args),
        VBP.is_ft_i64(Vd.Wasm.valid.func(c, fn_idx), k) && VBP.is_local_i64(locs, dst), hwf)
      +h1 = VBP.and_r(VBP.exprs_wf(locs, args),
        VBP.is_ft_i64(Vd.Wasm.valid.func(c, fn_idx), k) && VBP.is_local_i64(locs, dst), hwf)
      +hf = VBP.ft_i64_eq(Vd.Wasm.valid.func(c, fn_idx), k,
        VBP.and_l(VBP.is_ft_i64(Vd.Wasm.valid.func(c, fn_idx), k), VBP.is_local_i64(locs, dst), h1))
      +hdst = VBP.and_r(VBP.is_ft_i64(Vd.Wasm.valid.func(c, fn_idx), k), VBP.is_local_i64(locs, dst), h1)
      Tuple{poly, VBP.valid_go_seq(WEP.WEP.spec_exprs(args),
        [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
        c, Vd.Wasm.Stack{[], poly, locs},
        Vd.Wasm.Stack{VBP.push_i64s(k, []), poly, locs},
        Some{Vd.Wasm.Stack{[], poly, locs}},
        VBP.valid_exprs(c, locs, args, [], poly, hctx, hargs),
        VBP.valid_go_seq([Sx.Wasm.Instr.call{fn_idx}], [Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
          c, Vd.Wasm.Stack{VBP.push_i64s(k, []), poly, locs},
          Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs},
          Some{Vd.Wasm.Stack{[], poly, locs}},
          VBP.valid_call_i64(c, fn_idx, k, [], poly, locs, hf),
          VBP.valid_local_set_i64(c, dst, [], poly, locs, hdst)))}
    case Ir.Bir.Stmt.call{fn_idx, args, dst} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.call{fn_idx, args, dst}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.call_ref{+fn_ref, +type_idx, +args, +dst} VBP.StmtMode.stmt{+poly}:
      +k = List.length(&2, Ir.Bir.Expr, args)
      +r1 = VBP.expr_wf(locs, fn_ref) && (VBP.is_table0_for(c, type_idx) &&
        (VBP.is_ft_i64(Vd.Wasm.valid.functype(c, type_idx), k) && VBP.is_local_i64(locs, dst)))
      +hargs = VBP.and_l(VBP.exprs_wf(locs, args), r1, hwf)
      +h1 = VBP.and_r(VBP.exprs_wf(locs, args), r1, hwf)
      +r2 = VBP.is_table0_for(c, type_idx) && (VBP.is_ft_i64(Vd.Wasm.valid.functype(c, type_idx), k) && VBP.is_local_i64(locs, dst))
      +href = VBP.and_l(VBP.expr_wf(locs, fn_ref), r2, h1)
      +h2 = VBP.and_r(VBP.expr_wf(locs, fn_ref), r2, h1)
      +r3 = VBP.is_ft_i64(Vd.Wasm.valid.functype(c, type_idx), k) && VBP.is_local_i64(locs, dst)
      +htab = VBP.and_l(VBP.is_table0_for(c, type_idx), r3, h2)
      +h3 = VBP.and_r(VBP.is_table0_for(c, type_idx), r3, h2)
      +hft = VBP.ft_i64_eq(Vd.Wasm.valid.functype(c, type_idx), k,
        VBP.and_l(VBP.is_ft_i64(Vd.Wasm.valid.functype(c, type_idx), k), VBP.is_local_i64(locs, dst), h3))
      +hdst = VBP.and_r(VBP.is_ft_i64(Vd.Wasm.valid.functype(c, type_idx), k), VBP.is_local_i64(locs, dst), h3)
      +tail = {[WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.table_get{0}, Sx.Wasm.Instr.call_ref{type_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}] : List<&2, Sx.Wasm.Instr>}
      Tuple{poly, VBP.valid_go_seq(WEP.WEP.spec_exprs(args), WEP.WEP.ic(WEP.WEP.spec_expr(fn_ref), tail),
        c, Vd.Wasm.Stack{[], poly, locs},
        Vd.Wasm.Stack{VBP.push_i64s(k, []), poly, locs},
        Some{Vd.Wasm.Stack{[], poly, locs}},
        VBP.valid_exprs(c, locs, args, [], poly, hctx, hargs),
        VBP.valid_go_seq(WEP.WEP.spec_expr(fn_ref), tail,
          c, Vd.Wasm.Stack{VBP.push_i64s(k, []), poly, locs},
          Vd.Wasm.Stack{Con{Vd.Wasm.Operand.val{VBP.i64()}, VBP.push_i64s(k, [])}, poly, locs},
          Some{Vd.Wasm.Stack{[], poly, locs}},
          VBP.valid_expr(c, locs, fn_ref, VBP.push_i64s(k, []), poly, hctx, href),
          VBP.valid_call_ref_tail.of(c, type_idx, k, dst, poly, locs, Vd.Wasm.valid.table(c, 0), {==}, htab, hft, hdst)))}
    case Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.call_ref{fn_ref, type_idx, args, dst}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.ret{+val} VBP.StmtMode.stmt{+poly}:
      Tuple{True{}, VBP.valid_go_seq(WEP.WEP.spec_expr(val), [Sx.Wasm.Instr.return{}],
        c, Vd.Wasm.Stack{[], poly, locs},
        Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], poly, locs},
        Some{Vd.Wasm.Stack{[], True{}, locs}},
        VBP.valid_expr(c, locs, val, [], poly, hctx, hwf),
        VBP.valid_return_i64(c, poly, locs, VBP.bir_ctx_ret(c, hctx)))}
    case Ir.Bir.Stmt.ret{val} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.ret{val}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)
    case Ir.Bir.Stmt.halt{+status} VBP.StmtMode.stmt{+poly}:
      Tuple{True{}, VBP.valid_halt(c, status, poly, locs, VBP.bir_ctx_g3(c, hctx), VBP.bir_ctx_ret(c, hctx))}
    case Ir.Bir.Stmt.halt{status} VBP.StmtMode.arms{n, inner}:
      VBP.ft(VBP.mode_post(Ir.Bir.Stmt.halt{status}, VBP.StmtMode.arms{n, inner}, c, locs), hwf)

# THEOREM 2: Every well-formed Bir.Stmt validates under Wasm.valid.go, preserving
# empty value stack and locals (possibly becoming polymorphic after ret/halt).
def VBP.valid_stmt(
  +c: Vd.Wasm.Ctx, +locs: List<&2, Vd.Wasm.Local>, +s: Ir.Bir.Stmt, +poly: Bool,
  +hctx: {VBP.is_bir_ctx(c) == True{} : Bool},
  hwf: {VBP.stmt_wf(c, locs, s) == True{} : Bool}
) -> Sigma<Bool, p2 => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt(s), c, Vd.Wasm.Stack{[], poly, locs}) ==
                        Some{Vd.Wasm.Stack{[], p2, locs}} : Maybe<&2, Vd.Wasm.Stack>}>:
  VBP.valid_stmt.core(s, VBP.StmtMode.stmt{poly}, c, locs, hctx, hwf, Unit{})

# Bir.Func validation
# -------------------

def VBP.func_params(f: Ir.Bir.Func) -> Nat:
  match f:
    case Ir.Bir.Func{params, _, _, _}:
      params

def VBP.func_locals(f: Ir.Bir.Func) -> Nat:
  match f:
    case Ir.Bir.Func{_, locals, _, _}:
      locals

def VBP.func_body(f: Ir.Bir.Func) -> Ir.Bir.Stmt:
  match f:
    case Ir.Bir.Func{_, _, body, _}:
      body

def VBP.func_locs(f: Ir.Bir.Func) -> List<&2, Vd.Wasm.Local>:
  match f:
    case Ir.Bir.Func{params, locals, _, _}:
      List.append(&2, Vd.Wasm.Local,
        Vd.Wasm.valid.locals(EMP.EMP.repeat_i64(params), True{}),
        Vd.Wasm.valid.locals(WEP.WEP.spec_locals(locals), False{}))

def VBP.is_vals_ok_replicate_i64(+n: U32, k: Nat) ->
  {Vd.Wasm.valid.is_vals_ok(n, List.replicate(Sx.Wasm.Valtype, k, VBP.i64())) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      VBP.is_vals_ok_replicate_i64(n, p)

def VBP.is_vals_ok_spec_locals(+n: U32, locals: Nat) ->
  {Vd.Wasm.valid.is_vals_ok(n, WEP.WEP.spec_locals(locals)) == True{} : Bool}:
  match locals:
    case 0n:
      {==}
    case 1n+m:
      VBP.is_vals_ok_replicate_i64(n, U32.to_nat(U32.from_nat(1n+m)))

def VBP.valid_func.of(
  +c: Vd.Wasm.Ctx, +ty: U32, +params: Nat, +locals: Nat, +body: Ir.Bir.Stmt,
  hft: {Vd.Wasm.valid.functype(c, ty) == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(params), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>},
  rb: Sigma<Bool, p2 => {Vd.Wasm.valid.go(WEP.WEP.spec_stmt(body), Vd.Wasm.Ctx.func(c, [VBP.i64()]),
        Vd.Wasm.Stack{[], False{}, List.append(&2, Vd.Wasm.Local,
          Vd.Wasm.valid.locals(EMP.EMP.repeat_i64(params), True{}),
          Vd.Wasm.valid.locals(WEP.WEP.spec_locals(locals), False{}))}) ==
        Some{Vd.Wasm.Stack{[], p2, List.append(&2, Vd.Wasm.Local,
          Vd.Wasm.valid.locals(EMP.EMP.repeat_i64(params), True{}),
          Vd.Wasm.valid.locals(WEP.WEP.spec_locals(locals), False{}))}} : Maybe<&2, Vd.Wasm.Stack>}>
) -> {RP.RP.valid_code(c, ty, WEP.WEP.spec_func_code(locals, body)) == True{} : Bool}:
  match rb:
    case Tuple{+p2, eb}:
      +cf = Vd.Wasm.Ctx.func(c, [VBP.i64()])
      +locs = List.append(&2, Vd.Wasm.Local,
        Vd.Wasm.valid.locals(EMP.EMP.repeat_i64(params), True{}),
        Vd.Wasm.valid.locals(WEP.WEP.spec_locals(locals), False{}))
      +sf = {Vd.Wasm.Stack{[Vd.Wasm.Operand.val{VBP.i64()}], p2, locs} : Vd.Wasm.Stack}
      +efull = VBP.valid_go_seq(WEP.WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}],
        cf, Vd.Wasm.Stack{[], False{}, locs}, Vd.Wasm.Stack{[], p2, locs}, Some{sf}, eb, {==})
      RP.RP.valid_code_direct(c, ty, WEP.WEP.spec_func_code(locals, body),
        EMP.EMP.repeat_i64(params), [VBP.i64()], WEP.WEP.spec_locals(locals),
        WEP.WEP.ic(WEP.WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}]),
        sf, {==}, hft, VBP.is_vals_ok_spec_locals(Vd.Wasm.Ctx.ntypes(c), locals), efull, {==})

# THEOREM 3: Every well-formed Bir.Func lowered by Emit.func_body validates
# cleanly under Wasm.valid.is_func.of (RP.valid_code).
def VBP.valid_func(
  +c: Vd.Wasm.Ctx, +ty: U32, f: Ir.Bir.Func,
  +hctx: {VBP.is_bir_ctx(Vd.Wasm.Ctx.func(c, [VBP.i64()])) == True{} : Bool},
  hft: {Vd.Wasm.valid.functype(c, ty) == Some{Sx.Wasm.Functype{EMP.EMP.repeat_i64(VBP.func_params(f)), [VBP.i64()]}} : Maybe<&2, Sx.Wasm.Functype>},
  hwf: {VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.i64()]), VBP.func_locs(f), VBP.func_body(f)) == True{} : Bool}
) -> {RP.RP.valid_code(c, ty, WEP.WEP.spec_func_code(VBP.func_locals(f), VBP.func_body(f))) == True{} : Bool}:
  match f:
    case Ir.Bir.Func{+params, +locals, +body, _}:
      +cf = Vd.Wasm.Ctx.func(c, [VBP.i64()])
      +locs = List.append(&2, Vd.Wasm.Local,
        Vd.Wasm.valid.locals(EMP.EMP.repeat_i64(params), True{}),
        Vd.Wasm.valid.locals(WEP.WEP.spec_locals(locals), False{}))
      VBP.valid_func.of(c, ty, params, locals, body, hft,
        VBP.valid_stmt(cf, locs, body, False{}, hctx, hwf))


# 3. Universal Linked Module Binary Decode Proofs
# -----------------------------------------------

# 3A. Generic Nat / U32 / Decoder Monotonicity & Prefix Lemmas

def VBP.none_eq_some(-A: Data, -x: A, -G: Type, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  VBP.ft(G, Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_some(&2, A, m), None{}, Some{x}, h))

def VBP.decoded_val(-A: Data, d: Dc.Wasm.Decoded<A>) -> A:
  match d:
    case Dc.Wasm.Decoded{x, _}:
      x

def VBP.decoded_rest(-A: Data, d: Dc.Wasm.Decoded<A>) -> List<&2, Word(8n)>:
  match d:
    case Dc.Wasm.Decoded{_, r}:
      r

def VBP.some_val(-A: Data, +defv: A, m: Maybe<&2, A>) -> A:
  Maybe.default(&2, A, m, defv)

def VBP.nat_le_diff.step(+a: Nat, +b: Nat, r: Sigma<Nat, d => {Nat.add(a, d) == b : Nat}>) ->
  Sigma<Nat, d => {Nat.add(1n+a, d) == 1n+b : Nat}>:
  match r:
    case Tuple{d, e}:
      Tuple{d, Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, d), b, e)}

def VBP.nat_le_zero(b: Nat) -> {Nat.is_le(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def VBP.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def VBP.nat_le_diff(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) ->
  Sigma<Nat, d => {Nat.add(a, d) == b : Nat}>:
  match a b:
    case 0n b:
      Tuple{b, {==}}
    case 1n+ap 0n:
      VBP.ft(Sigma<Nat, d => {Nat.add(1n+ap, d) == 0n : Nat}>, h)
    case 1n+(+ap) 1n+(+bp):
      VBP.nat_le_diff.step(ap, bp, VBP.nat_le_diff(ap, bp, h))

def VBP.nat_le_trans(a: Nat, b: Nat, c: Nat,
  h1: {Nat.is_le(a, b) == True{} : Bool},
  h2: {Nat.is_le(b, c) == True{} : Bool}
) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ c:
      VBP.nat_le_zero(c)
    case 1n+ap 0n _:
      VBP.ft({Nat.is_le(1n+ap, c) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n:
      VBP.ft({False{} == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp:
      VBP.nat_le_trans(ap, bp, cp, h1, h2)

def VBP.nat_le_succ(n: Nat) -> {Nat.is_le(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      VBP.nat_le_succ(p)

def VBP.nat_le_add_r(a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      VBP.nat_le_zero(b)
    case 1n+ap:
      VBP.nat_le_add_r(ap, b)

def VBP.nat_le_add_l(a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      WEP.WEP.nat_le_refl(b)
    case 1n+(+ap):
      VBP.nat_le_trans(b, Nat.add(ap, b), 1n+Nat.add(ap, b),
        VBP.nat_le_add_l(ap, b), VBP.nat_le_succ(Nat.add(ap, b)))

def VBP.nat_le_of_eq(+a: Nat, +b: Nat, e: {a == b : Nat}) -> {Nat.is_le(a, b) == True{} : Bool}:
  %Equal.sym(Nat, a, b, e) : {Nat.is_le(_, b) == True{} : Bool}
  WEP.WEP.nat_le_refl(b)

def VBP.nat_double_nz(x: Nat, h: {Nat.is_eq(Nat.double(x), 0n) == False{} : Bool}) ->
  {Nat.is_eq(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      h
    case 1n+_:
      {==}

def VBP.word_to_nat_inc_nz(n: Nat, w: Word(n),
  h: {Nat.is_eq(Word.to_nat(n, Word.inc(n, w)), 0n) == False{} : Bool}
) -> {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          VBP.ft({0n == 1n : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+p):
      match w:
        case WCon{False{}, t}:
          {==}
        case WCon{True{}, +t}:
          +ht: {Nat.is_eq(Word.to_nat(p, Word.inc(p, t)), 0n) == False{} : Bool} =
            VBP.nat_double_nz(Word.to_nat(p, Word.inc(p, t)), h)
          +ih = VBP.word_to_nat_inc_nz(p, t, ht)
          Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t), ih)

def VBP.u32_fit_pred.of(+n: Nat, u: U32,
  +h: {U32.to_nat(U32.inc(u)) == 1n+n : Nat}
) -> {U32.to_nat(u) == n : Nat}:
  match u:
    case U32{+w}:
      +hnz: {Nat.is_eq(Word.to_nat(32n, Word.inc(32n, w)), 0n) == False{} : Bool} =
        Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), Word.to_nat(32n, Word.inc(32n, w)), 1n+n, h)
      +e = Equal.trans(Nat, 1n+Word.to_nat(32n, w), Word.to_nat(32n, Word.inc(32n, w)), 1n+n,
        Equal.sym(Nat, Word.to_nat(32n, Word.inc(32n, w)), 1n+Word.to_nat(32n, w),
          VBP.word_to_nat_inc_nz(32n, w, hnz)), h)
      Equal.cong(Nat, Nat, x => VBP.nat_pred(x), 1n+Word.to_nat(32n, w), 1n+n, e)

def VBP.u32_fit_pred(+n: Nat, h: {U32.to_nat(U32.from_nat(1n+n)) == 1n+n : Nat}) ->
  {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  VBP.u32_fit_pred.of(n, U32.from_nat(n), h)

def VBP.u32_fit_sub(d: Nat, +a: Nat, h: {U32.to_nat(U32.from_nat(Nat.add(a, d))) == Nat.add(a, d) : Nat}) ->
  {U32.to_nat(U32.from_nat(a)) == a : Nat}:
  match d:
    case 0n:
      %WEP.WEP.nat_add_zero(a) : {U32.to_nat(U32.from_nat(_)) == _ : Nat}
      h
    case 1n+(+dp):
      +h2: {U32.to_nat(U32.from_nat(1n+Nat.add(a, dp))) == 1n+Nat.add(a, dp) : Nat} =
        (%WEP.WEP.nat_add_succ(a, dp) : {U32.to_nat(U32.from_nat(_)) == _ : Nat}; h)
      VBP.u32_fit_sub(dp, a, VBP.u32_fit_pred(Nat.add(a, dp), h2))

def VBP.u32_fit_le.of(+a: Nat, +b: Nat,
  r: Sigma<Nat, d => {Nat.add(a, d) == b : Nat}>,
  hb: {U32.to_nat(U32.from_nat(b)) == b : Nat}
) -> {U32.to_nat(U32.from_nat(a)) == a : Nat}:
  match r:
    case Tuple{+d, e}:
      +h2: {U32.to_nat(U32.from_nat(Nat.add(a, d))) == Nat.add(a, d) : Nat} =
        (%Equal.sym(Nat, Nat.add(a, d), b, e) : {U32.to_nat(U32.from_nat(_)) == _ : Nat}; hb)
      VBP.u32_fit_sub(d, a, h2)

def VBP.u32_fit_le(+a: Nat, +b: Nat, hle: {Nat.is_le(a, b) == True{} : Bool},
  hb: {U32.to_nat(U32.from_nat(b)) == b : Nat}
) -> {U32.to_nat(U32.from_nat(a)) == a : Nat}:
  VBP.u32_fit_le.of(a, b, VBP.nat_le_diff(a, b, hle), hb)

def VBP.word_add_one_inc(n: Nat, w: Word(n), c: Bool) ->
  {Word.adc(n, w, Word.zero(n), False{}, c) == Bool.pick(Word(n), c, Word.inc(n, w), w) : Word(n)}:
  match n:
    case 0n:
      match w c:
        case WNil{} True{}: {==}
        case WNil{} False{}: {==}
    case 1n+(+p):
      match w c:
        case WCon{False{}, +t} False{}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
            Word.adc(p, t, Word.zero(p), False{}, False{}), t, VBP.word_add_one_inc(p, t, False{}))
        case WCon{True{}, +t} False{}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
            Word.adc(p, t, Word.zero(p), False{}, False{}), t, VBP.word_add_one_inc(p, t, False{}))
        case WCon{False{}, +t} True{}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r},
            Word.adc(p, t, Word.zero(p), False{}, False{}), t, VBP.word_add_one_inc(p, t, False{}))
        case WCon{True{}, +t} True{}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r},
            Word.adc(p, t, Word.zero(p), False{}, True{}), Word.inc(p, t), VBP.word_add_one_inc(p, t, True{}))

def VBP.u32_add1_is_inc(u: U32) -> {U32.add(u, 1) == U32.inc(u) : U32}:
  match u:
    case U32{WCon{False{}, +t}}:
      Equal.cong(Word(31n), U32, r => U32{WCon{True{}, r}},
        Word.adc(31n, t, Word.zero(31n), False{}, False{}), t, VBP.word_add_one_inc(31n, t, False{}))
    case U32{WCon{True{}, +t}}:
      Equal.cong(Word(31n), U32, r => U32{WCon{False{}, r}},
        Word.adc(31n, t, Word.zero(31n), False{}, True{}), Word.inc(31n, t), VBP.word_add_one_inc(31n, t, True{}))

def VBP.emit_len_go_eq(-A: Data, xs: List<&2, A>, +k: Nat) ->
  {Em.Emit.len.go(A, xs, U32.from_nat(k)) == U32.from_nat(Nat.add(k, List.length(&2, A, xs))) : U32}:
  match xs:
    case Nil{}:
      Equal.cong(Nat, U32, x => U32.from_nat(x), k, Nat.add(k, 0n),
        Equal.sym(Nat, Nat.add(k, 0n), k, WEP.WEP.nat_add_zero(k)))
    case Con{_, +rest}:
      Equal.trans(U32,
        Em.Emit.len.go(A, rest, U32.add(U32.from_nat(k), 1)),
        U32.from_nat(Nat.add(1n+k, List.length(&2, A, rest))),
        U32.from_nat(Nat.add(k, 1n+List.length(&2, A, rest))),
        Equal.trans(U32,
          Em.Emit.len.go(A, rest, U32.add(U32.from_nat(k), 1)),
          Em.Emit.len.go(A, rest, U32.from_nat(1n+k)),
          U32.from_nat(Nat.add(1n+k, List.length(&2, A, rest))),
          Equal.cong(U32, U32, u => Em.Emit.len.go(A, rest, u),
            U32.add(U32.from_nat(k), 1), U32.from_nat(1n+k), VBP.u32_add1_is_inc(U32.from_nat(k))),
          VBP.emit_len_go_eq(A, rest, 1n+k)),
        Equal.cong(Nat, U32, x => U32.from_nat(x),
          1n+Nat.add(k, List.length(&2, A, rest)), Nat.add(k, 1n+List.length(&2, A, rest)),
          Equal.sym(Nat, Nat.add(k, 1n+List.length(&2, A, rest)), 1n+Nat.add(k, List.length(&2, A, rest)),
            WEP.WEP.nat_add_succ(k, List.length(&2, A, rest)))))

def VBP.emit_len_eq(-A: Data, +xs: List<&2, A>) ->
  {Em.Emit.len(A, xs) == U32.from_nat(List.length(&2, A, xs)) : U32}:
  VBP.emit_len_go_eq(A, xs, 0n)

# Generic decoder prefix-append lemmas (reuse RP.decode_* as black boxes!)

def VBP.has_append.if(z: Bool, +rest: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +n: U32,
  h: {Dc.Wasm.has.if(z, u => Dc.Wasm.has(rest, U32.sub(n, 1))) == True{} : Bool},
  ih: @hh: {Dc.Wasm.has(rest, U32.sub(n, 1)) == True{} : Bool} -> {Dc.Wasm.has(List.append(&2, Word(8n), rest, more), U32.sub(n, 1)) == True{} : Bool}
) -> {Dc.Wasm.has.if(z, u => Dc.Wasm.has(List.append(&2, Word(8n), rest, more), U32.sub(n, 1))) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      ih(h)

def VBP.has_append(xs: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +n: U32,
  h: {Dc.Wasm.has(xs, n) == True{} : Bool}
) -> {Dc.Wasm.has(List.append(&2, Word(8n), xs, more), n) == True{} : Bool}:
  match xs:
    case Nil{}:
      WEP.WEP.has_of_zero(more, n, h)
    case Con{_, +rest}:
      VBP.has_append.if(U32.is_zero(n), rest, more, n, h, hh => VBP.has_append(rest, more, U32.sub(n, 1), hh))

def VBP.decode_take_append.step(
  +p: Nat, +b: Word(8n), +rest: List<&2, Word(8n)>, +more: List<&2, Word(8n)>,
  +c: List<&2, Word(8n)>, +r2: List<&2, Word(8n)>,
  m: Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>,
  +em: {Dc.Wasm.decode.take(p, rest) == m : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>},
  h: {Dc.Wasm.decode.cons(Word(8n), b, Dc.Wasm.decode.take(p, rest)) == Some{Dc.Wasm.Decoded{c, r2}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>},
  ih: @+c0: List<&2, Word(8n)> -> @+r0: List<&2, Word(8n)> ->
      @hm: {Dc.Wasm.decode.take(p, rest) == Some{Dc.Wasm.Decoded{c0, r0}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>} ->
      {Dc.Wasm.decode.take(p, List.append(&2, Word(8n), rest, more)) == Some{Dc.Wasm.Decoded{c0, List.append(&2, Word(8n), r0, more)}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Dc.Wasm.decode.cons(Word(8n), b, Dc.Wasm.decode.take(p, List.append(&2, Word(8n), rest, more))) ==
      Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match m:
    case None{}:
      +h2: {Dc.Wasm.decode.cons(Word(8n), b, None{}) == Some{Dc.Wasm.Decoded{c, r2}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>} =
        (%em : {Dc.Wasm.decode.cons(Word(8n), b, _) == Some{Dc.Wasm.Decoded{c, r2}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}; h)
      VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Word(8n)>>, Dc.Wasm.Decoded{c, r2},
        {Dc.Wasm.decode.cons(Word(8n), b, Dc.Wasm.decode.take(p, List.append(&2, Word(8n), rest, more))) ==
         Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}, h2)
    case Some{Dc.Wasm.Decoded{+c0, +r0}}:
      +h2: {Dc.Wasm.decode.cons(Word(8n), b, Some{Dc.Wasm.Decoded{c0, r0}}) == Some{Dc.Wasm.Decoded{c, r2}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>} =
        (%em : {Dc.Wasm.decode.cons(Word(8n), b, _) == Some{Dc.Wasm.Decoded{c, r2}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}; h)
      +ec = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, List<&2, Word(8n)>,
        mm => VBP.decoded_val(List<&2, Word(8n)>, VBP.some_val(Dc.Wasm.Decoded<List<&2, Word(8n)>>, Dc.Wasm.Decoded{Con{b, c0}, r0}, mm)),
        Some{Dc.Wasm.Decoded{Con{b, c0}, r0}}, Some{Dc.Wasm.Decoded{c, r2}}, h2)
      +er = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, List<&2, Word(8n)>,
        mm => VBP.decoded_rest(List<&2, Word(8n)>, VBP.some_val(Dc.Wasm.Decoded<List<&2, Word(8n)>>, Dc.Wasm.Decoded{Con{b, c0}, r0}, mm)),
        Some{Dc.Wasm.Decoded{Con{b, c0}, r0}}, Some{Dc.Wasm.Decoded{c, r2}}, h2)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>,
        Dc.Wasm.decode.take(p, List.append(&2, Word(8n), rest, more)),
        Some{Dc.Wasm.Decoded{c0, List.append(&2, Word(8n), r0, more)}}, ih(c0, r0, em)) :
        {Dc.Wasm.decode.cons(Word(8n), b, _) == Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
      %Equal.sym(List<&2, Word(8n)>, Con{b, c0}, c, ec) :
        {Some{Dc.Wasm.Decoded{_, List.append(&2, Word(8n), r0, more)}} == Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>,
        r => Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r, more)}}, r0, r2, er)

def VBP.decode_take_append(
  n: Nat, xs: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +r2: List<&2, Word(8n)>,
  +h: {Dc.Wasm.decode.take(n, xs) == Some{Dc.Wasm.Decoded{c, r2}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Dc.Wasm.decode.take(n, List.append(&2, Word(8n), xs, more)) ==
      Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}:
  match n xs:
    case 0n _:
      +ec = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, List<&2, Word(8n)>,
        m => VBP.decoded_val(List<&2, Word(8n)>, VBP.some_val(Dc.Wasm.Decoded<List<&2, Word(8n)>>, Dc.Wasm.Decoded{Nil{}, xs}, m)),
        Some{Dc.Wasm.Decoded{Nil{}, xs}}, Some{Dc.Wasm.Decoded{c, r2}}, h)
      +er = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>, List<&2, Word(8n)>,
        m => VBP.decoded_rest(List<&2, Word(8n)>, VBP.some_val(Dc.Wasm.Decoded<List<&2, Word(8n)>>, Dc.Wasm.Decoded{Nil{}, xs}, m)),
        Some{Dc.Wasm.Decoded{Nil{}, xs}}, Some{Dc.Wasm.Decoded{c, r2}}, h)
      %Equal.sym(List<&2, Word(8n)>, Nil{}, c, ec) :
        {Some{Dc.Wasm.Decoded{_, List.append(&2, Word(8n), xs, more)}} == Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>,
        r => Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r, more)}}, xs, r2, er)
    case 1n+p Nil{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Word(8n)>>, Dc.Wasm.Decoded{c, r2},
        {Dc.Wasm.decode.take(1n+p, more) == Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>}, h)
    case 1n+(+p) Con{+b, +rest}:
      VBP.decode_take_append.step(p, b, rest, more, c, r2, Dc.Wasm.decode.take(p, rest), {==}, h,
        +c0 => +r0 => hm => VBP.decode_take_append(p, rest, more, c0, r0, hm))

def VBP.decode_uleb_append.small(
  +k: Nat, +b: Word(8n), +rest: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +w: Word(k), +r2: List<&2, Word(8n)>,
  last: Bool, x: Maybe<&2, Word(k)>,
  +h: {Dc.Wasm.decode.leb.if(Word(k), last, x, rest, r => None{}) == Some{Dc.Wasm.Decoded{w, r2}} : Maybe<&2, Dc.Wasm.Decoded<Word(k)>>}
) -> {Dc.Wasm.decode.leb.if(Word(k), last, x, List.append(&2, Word(8n), rest, more), r => None{}) ==
      Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(k)>>}:
  match last x:
    case True{} None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Word(k)>, Dc.Wasm.Decoded{w, r2},
        {None{} == Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(k)>>}, h)
    case False{} _:
      VBP.none_eq_some(Dc.Wasm.Decoded<Word(k)>, Dc.Wasm.Decoded{w, r2},
        {None{} == Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(k)>>}, h)
    case True{} Some{+v}:
      +ew = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(k)>>, Word(k),
        m => VBP.decoded_val(Word(k), VBP.some_val(Dc.Wasm.Decoded<Word(k)>, Dc.Wasm.Decoded{v, rest}, m)),
        Some{Dc.Wasm.Decoded{v, rest}}, Some{Dc.Wasm.Decoded{w, r2}}, h)
      +er = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(k)>>, List<&2, Word(8n)>,
        m => VBP.decoded_rest(Word(k), VBP.some_val(Dc.Wasm.Decoded<Word(k)>, Dc.Wasm.Decoded{v, rest}, m)),
        Some{Dc.Wasm.Decoded{v, rest}}, Some{Dc.Wasm.Decoded{w, r2}}, h)
      %Equal.sym(Word(k), v, w, ew) :
        {Some{Dc.Wasm.Decoded{_, List.append(&2, Word(8n), rest, more)}} == Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(k)>>}
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Word(k)>>,
        r => Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r, more)}}, rest, r2, er)

def VBP.decode_uleb_append.more(
  +p: Nat, +b: Word(8n), +rest: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +w: Word(8n+p), +r2: List<&2, Word(8n)>,
  m: Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>,
  em: {Dc.Wasm.decode.uleb(1n+p, rest) == m : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>},
  +h: {Dc.Wasm.decode.leb.more(p, b, m) == Some{Dc.Wasm.Decoded{w, r2}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>},
  ih: @+w0: Word(1n+p) -> @+r0: List<&2, Word(8n)> ->
      @hm: {Dc.Wasm.decode.uleb(1n+p, rest) == Some{Dc.Wasm.Decoded{w0, r0}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>} ->
      {Dc.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), rest, more)) ==
       Some{Dc.Wasm.Decoded{w0, List.append(&2, Word(8n), r0, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}
) -> {Dc.Wasm.decode.leb.more(p, b, Dc.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), rest, more))) ==
      Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match m:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Word(8n+p)>, Dc.Wasm.Decoded{w, r2},
        {Dc.Wasm.decode.leb.more(p, b, Dc.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), rest, more))) ==
         Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}, h)
    case Some{Dc.Wasm.Decoded{+w0, +r0}}:
      +catw = Dc.Wasm.word.cat(7n, 1n+p, Sd.Word.low(7n, 1n, b), w0)
      +ew = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>, Word(8n+p),
        mm => VBP.decoded_val(Word(8n+p), VBP.some_val(Dc.Wasm.Decoded<Word(8n+p)>, Dc.Wasm.Decoded{catw, r0}, mm)),
        Some{Dc.Wasm.Decoded{catw, r0}}, Some{Dc.Wasm.Decoded{w, r2}}, h)
      +er = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>, List<&2, Word(8n)>,
        mm => VBP.decoded_rest(Word(8n+p), VBP.some_val(Dc.Wasm.Decoded<Word(8n+p)>, Dc.Wasm.Decoded{catw, r0}, mm)),
        Some{Dc.Wasm.Decoded{catw, r0}}, Some{Dc.Wasm.Decoded{w, r2}}, h)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>,
        Dc.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), rest, more)),
        Some{Dc.Wasm.Decoded{w0, List.append(&2, Word(8n), r0, more)}}, ih(w0, r0, em)) :
        {Dc.Wasm.decode.leb.more(p, b, _) == Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      %Equal.sym(Word(8n+p), catw, w, ew) :
        {Some{Dc.Wasm.Decoded{_, List.append(&2, Word(8n), r0, more)}} == Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>,
        r => Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r, more)}}, r0, r2, er)

def VBP.decode_uleb_append.big(
  +p: Nat, +b: Word(8n), +rest: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +w: Word(8n+p), +r2: List<&2, Word(8n)>,
  last: Bool, x: Maybe<&2, Word(8n+p)>,
  +h: {Dc.Wasm.decode.leb.if(Word(8n+p), last, x, rest, r => Dc.Wasm.decode.leb.more(p, b, Dc.Wasm.decode.uleb(1n+p, r))) ==
      Some{Dc.Wasm.Decoded{w, r2}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>},
  ih: @+w0: Word(1n+p) -> @+r0: List<&2, Word(8n)> ->
      @hm: {Dc.Wasm.decode.uleb(1n+p, rest) == Some{Dc.Wasm.Decoded{w0, r0}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>} ->
      {Dc.Wasm.decode.uleb(1n+p, List.append(&2, Word(8n), rest, more)) ==
       Some{Dc.Wasm.Decoded{w0, List.append(&2, Word(8n), r0, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(1n+p)>>}
) -> {Dc.Wasm.decode.leb.if(Word(8n+p), last, x, List.append(&2, Word(8n), rest, more),
        r => Dc.Wasm.decode.leb.more(p, b, Dc.Wasm.decode.uleb(1n+p, r))) ==
      Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}:
  match last x:
    case True{} None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Word(8n+p)>, Dc.Wasm.Decoded{w, r2},
        {None{} == Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}, h)
    case True{} Some{+v}:
      +ew = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>, Word(8n+p),
        m => VBP.decoded_val(Word(8n+p), VBP.some_val(Dc.Wasm.Decoded<Word(8n+p)>, Dc.Wasm.Decoded{v, rest}, m)),
        Some{Dc.Wasm.Decoded{v, rest}}, Some{Dc.Wasm.Decoded{w, r2}}, h)
      +er = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>, List<&2, Word(8n)>,
        m => VBP.decoded_rest(Word(8n+p), VBP.some_val(Dc.Wasm.Decoded<Word(8n+p)>, Dc.Wasm.Decoded{v, rest}, m)),
        Some{Dc.Wasm.Decoded{v, rest}}, Some{Dc.Wasm.Decoded{w, r2}}, h)
      %Equal.sym(Word(8n+p), v, w, ew) :
        {Some{Dc.Wasm.Decoded{_, List.append(&2, Word(8n), rest, more)}} == Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>}
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, Dc.Wasm.Decoded<Word(8n+p)>>,
        r => Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r, more)}}, rest, r2, er)
    case False{} _:
      VBP.decode_uleb_append.more(p, b, rest, more, w, r2, Dc.Wasm.decode.uleb(1n+p, rest), {==}, h, ih)

def VBP.decode_uleb_append(
  n: Nat, xs: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +w: Word(n), +r2: List<&2, Word(8n)>,
  h: {Dc.Wasm.decode.uleb(n, xs) == Some{Dc.Wasm.Decoded{w, r2}} : Maybe<&2, Dc.Wasm.Decoded<Word(n)>>}
) -> {Dc.Wasm.decode.uleb(n, List.append(&2, Word(8n), xs, more)) ==
      Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(n)>>}:
  match n xs:
    case _ Nil{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Word(n)>, Dc.Wasm.Decoded{w, r2},
        {Dc.Wasm.decode.uleb(n, more) == Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r2, more)}} : Maybe<&2, Dc.Wasm.Decoded<Word(n)>>}, h)
    case 8n+(+p) Con{+b, +rest}:
      VBP.decode_uleb_append.big(p, b, rest, more, w, r2, Dc.Wasm.byte.is_last(b),
        Dc.Wasm.word.fit(8n+p, 7n, Sd.Word.low(7n, 1n, b)), h,
        +w0 => +r0 => hm => VBP.decode_uleb_append(1n+p, rest, more, w0, r0, hm))
    case 0n Con{+b, +rest}:
      VBP.decode_uleb_append.small(0n, b, rest, more, w, r2, Dc.Wasm.byte.is_last(b),
        Dc.Wasm.word.fit(0n, 7n, Sd.Word.low(7n, 1n, b)), h)
    case 1n Con{+b, +rest}:
      VBP.decode_uleb_append.small(1n, b, rest, more, w, r2, Dc.Wasm.byte.is_last(b),
        Dc.Wasm.word.fit(1n, 7n, Sd.Word.low(7n, 1n, b)), h)
    case 2n Con{+b, +rest}:
      VBP.decode_uleb_append.small(2n, b, rest, more, w, r2, Dc.Wasm.byte.is_last(b),
        Dc.Wasm.word.fit(2n, 7n, Sd.Word.low(7n, 1n, b)), h)
    case 3n Con{+b, +rest}:
      VBP.decode_uleb_append.small(3n, b, rest, more, w, r2, Dc.Wasm.byte.is_last(b),
        Dc.Wasm.word.fit(3n, 7n, Sd.Word.low(7n, 1n, b)), h)
    case 4n Con{+b, +rest}:
      VBP.decode_uleb_append.small(4n, b, rest, more, w, r2, Dc.Wasm.byte.is_last(b),
        Dc.Wasm.word.fit(4n, 7n, Sd.Word.low(7n, 1n, b)), h)
    case 5n Con{+b, +rest}:
      VBP.decode_uleb_append.small(5n, b, rest, more, w, r2, Dc.Wasm.byte.is_last(b),
        Dc.Wasm.word.fit(5n, 7n, Sd.Word.low(7n, 1n, b)), h)
    case 6n Con{+b, +rest}:
      VBP.decode_uleb_append.small(6n, b, rest, more, w, r2, Dc.Wasm.byte.is_last(b),
        Dc.Wasm.word.fit(6n, 7n, Sd.Word.low(7n, 1n, b)), h)
    case 7n Con{+b, +rest}:
      VBP.decode_uleb_append.small(7n, b, rest, more, w, r2, Dc.Wasm.byte.is_last(b),
        Dc.Wasm.word.fit(7n, 7n, Sd.Word.low(7n, 1n, b)), h)

def VBP.decode_whole_append(
  -A: Data, m: Maybe<&2, Dc.Wasm.Decoded<A>>, +r2: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +x: A,
  +h: {Dc.Wasm.decode.whole(A, m, r2) == Some{Dc.Wasm.Decoded{x, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<A>>}
) -> {Dc.Wasm.decode.whole(A, m, List.append(&2, Word(8n), r2, more)) == Some{Dc.Wasm.Decoded{x, more}} : Maybe<&2, Dc.Wasm.Decoded<A>>}:
  match m:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<A>, Dc.Wasm.Decoded{x, Nil{}},
        {None{} == Some{Dc.Wasm.Decoded{x, more}} : Maybe<&2, Dc.Wasm.Decoded<A>>}, h)
    case Some{Dc.Wasm.Decoded{+v, Con{_, _}}}:
      VBP.none_eq_some(Dc.Wasm.Decoded<A>, Dc.Wasm.Decoded{x, Nil{}},
        {None{} == Some{Dc.Wasm.Decoded{x, more}} : Maybe<&2, Dc.Wasm.Decoded<A>>}, h)
    case Some{Dc.Wasm.Decoded{+v, Nil{}}}:
      +ex = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<A>>, A,
        mm => VBP.decoded_val(A, VBP.some_val(Dc.Wasm.Decoded<A>, Dc.Wasm.Decoded{v, r2}, mm)),
        Some{Dc.Wasm.Decoded{v, r2}}, Some{Dc.Wasm.Decoded{x, Nil{}}}, h)
      +er = Equal.cong(Maybe<&2, Dc.Wasm.Decoded<A>>, List<&2, Word(8n)>,
        mm => VBP.decoded_rest(A, VBP.some_val(Dc.Wasm.Decoded<A>, Dc.Wasm.Decoded{v, r2}, mm)),
        Some{Dc.Wasm.Decoded{v, r2}}, Some{Dc.Wasm.Decoded{x, Nil{}}}, h)
      %Equal.sym(A, v, x, ex) :
        {Some{Dc.Wasm.Decoded{_, List.append(&2, Word(8n), r2, more)}} == Some{Dc.Wasm.Decoded{x, more}} : Maybe<&2, Dc.Wasm.Decoded<A>>}
      %Equal.sym(List<&2, Word(8n)>, r2, Nil{}, er) :
        {Some{Dc.Wasm.Decoded{x, List.append(&2, Word(8n), _, more)}} == Some{Dc.Wasm.Decoded{x, more}} : Maybe<&2, Dc.Wasm.Decoded<A>>}
      {==}

def VBP.decode_code_append.take(
  +f: Nat, +n: Nat, +r: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +code: Dc.Wasm.Code,
  mt: Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>,
  emt: {Dc.Wasm.decode.take(n, r) == mt : Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>},
  h: {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, mt,
        c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2)) ==
      Some{Dc.Wasm.Decoded{code, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, List.append(&2, Word(8n), r, more)),
        c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2)) ==
      Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match mt:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Dc.Wasm.Code>, Dc.Wasm.Decoded{code, Nil{}},
        {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, List.append(&2, Word(8n), r, more)),
          c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2)) ==
         Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, h)
    case Some{Dc.Wasm.Decoded{+c, +r2}}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>,
        Dc.Wasm.decode.take(n, List.append(&2, Word(8n), r, more)),
        Some{Dc.Wasm.Decoded{c, List.append(&2, Word(8n), r2, more)}},
        VBP.decode_take_append(n, r, more, c, r2, emt)) :
        {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, _,
          c0 => r0 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c0), r0)) ==
         Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      VBP.decode_whole_append(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2, more, code, h)

def VBP.decode_code_append.has(
  +f: Nat, +k: U32, +r: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +code: Dc.Wasm.Code,
  ok: Bool, eok: {Dc.Wasm.has(r, k) == ok : Bool},
  h: {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, Dc.Wasm.decode.count.if(ok, k, r),
        n => r1 => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r1),
          c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2))) ==
      Some{Dc.Wasm.Decoded{code, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, Dc.Wasm.decode.count.if(Dc.Wasm.has(List.append(&2, Word(8n), r, more), k), k, List.append(&2, Word(8n), r, more)),
        n => r1 => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r1),
          c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2))) ==
      Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match ok:
    case False{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Dc.Wasm.Code>, Dc.Wasm.Decoded{code, Nil{}},
        {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, Dc.Wasm.decode.count.if(Dc.Wasm.has(List.append(&2, Word(8n), r, more), k), k, List.append(&2, Word(8n), r, more)),
          n => r1 => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r1),
            c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2))) ==
         Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, h)
    case True{}:
      %Equal.sym(Bool, Dc.Wasm.has(List.append(&2, Word(8n), r, more), k), True{}, VBP.has_append(r, more, k, eok)) :
        {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, Dc.Wasm.decode.count.if(_, k, List.append(&2, Word(8n), r, more)),
          n => r1 => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r1),
            c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2))) ==
         Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      VBP.decode_code_append.take(f, U32.to_nat(k), r, more, code, Dc.Wasm.decode.take(U32.to_nat(k), r), {==}, h)

def VBP.decode_code_append.uleb(
  +f: Nat, +bs: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +code: Dc.Wasm.Code,
  mu: Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>,
  emu: {Dc.Wasm.decode.uleb(32n, bs) == mu : Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>},
  h: {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code,
        Dc.Wasm.decode.bind(U32, Nat, Dc.Wasm.decode.map(Word(32n), U32, w => U32{w}, mu),
          +k => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, k), k, r)),
        n => r1 => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r1),
          c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2))) ==
      Some{Dc.Wasm.Decoded{code, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.code(f, List.append(&2, Word(8n), bs, more)) ==
      Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match mu:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Dc.Wasm.Code>, Dc.Wasm.Decoded{code, Nil{}},
        {Dc.Wasm.decode.code(f, List.append(&2, Word(8n), bs, more)) == Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, h)
    case Some{Dc.Wasm.Decoded{+w, +r}}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(32n)>>,
        Dc.Wasm.decode.uleb(32n, List.append(&2, Word(8n), bs, more)),
        Some{Dc.Wasm.Decoded{w, List.append(&2, Word(8n), r, more)}},
        VBP.decode_uleb_append(32n, bs, more, w, r, emu)) :
        {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code,
          Dc.Wasm.decode.bind(U32, Nat, Dc.Wasm.decode.map(Word(32n), U32, w0 => U32{w0}, _),
            +k => +r1 => Dc.Wasm.decode.count.if(Dc.Wasm.has(r1, k), k, r1)),
          n => r1 => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r1),
            c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2))) ==
         Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      VBP.decode_code_append.has(f, U32{w}, r, more, code, Dc.Wasm.has(r, U32{w}), {==}, h)

# Black-box trailing-bytes framing for ANY decode.code proof (reuses RP.decode_*!)
def VBP.decode_code_append(
  +f: Nat, +bs: List<&2, Word(8n)>, +more: List<&2, Word(8n)>, +code: Dc.Wasm.Code,
  h: {Dc.Wasm.decode.code(f, bs) == Some{Dc.Wasm.Decoded{code, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.code(f, List.append(&2, Word(8n), bs, more)) ==
      Some{Dc.Wasm.Decoded{code, more}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  VBP.decode_code_append.uleb(f, bs, more, code, Dc.Wasm.decode.uleb(32n, bs), {==}, h)

# Fuel monotonicity for Wasm.decode.instrs.go and Wasm.decode.code
def VBP.decode_instrs_mono.then(
  +p: Nat, +extra: Nat, +xs: List<&2, Sx.Wasm.Instr>,
  +res: Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>,
  t: Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Token>>,
  st: List<&2, Dc.Wasm.Open>,
  h: {Dc.Wasm.decode.instrs.then(t, xs, st, r => ys => st2 => Dc.Wasm.decode.instrs.go(p, r, ys, st2)) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>},
  ih: @+r: List<&2, Word(8n)> -> @+ys: List<&2, Sx.Wasm.Instr> -> @+st2: List<&2, Dc.Wasm.Open> ->
      @hh: {Dc.Wasm.decode.instrs.go(p, r, ys, st2) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>} ->
      {Dc.Wasm.decode.instrs.go(Nat.add(p, extra), r, ys, st2) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
) -> {Dc.Wasm.decode.instrs.then(t, xs, st, r => ys => st2 => Dc.Wasm.decode.instrs.go(Nat.add(p, extra), r, ys, st2)) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  match t:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>, res,
        {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}, h)
    case Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{+x}, +r}}:
      ih(r, Con{x, xs}, st, h)
    case Some{Dc.Wasm.Decoded{Dc.Wasm.Token.start{+hd}, +r}}:
      ih(r, Nil{}, Con{Dc.Wasm.Open{hd, xs}, st}, h)
    case Some{Dc.Wasm.Decoded{Dc.Wasm.Token.else{}, +r}}:
      match st:
        case Con{Dc.Wasm.Open{Dc.Wasm.Head.if{+bt}, +before}, +outer}:
          ih(r, Nil{}, Con{Dc.Wasm.Open{Dc.Wasm.Head.else{bt, List.reverse(&2, Sx.Wasm.Instr, xs)}, before}, outer}, h)
        case Nil{}:
          VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>, res,
            {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}, h)
        case Con{Dc.Wasm.Open{Dc.Wasm.Head.block{_}, _}, _}:
          VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>, res,
            {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}, h)
        case Con{Dc.Wasm.Open{Dc.Wasm.Head.loop{_}, _}, _}:
          VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>, res,
            {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}, h)
        case Con{Dc.Wasm.Open{Dc.Wasm.Head.else{_, _}, _}, _}:
          VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>, res,
            {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}, h)
        case Con{Dc.Wasm.Open{Dc.Wasm.Head.try_table{_, _}, _}, _}:
          VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>, res,
            {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}, h)
    case Some{Dc.Wasm.Decoded{Dc.Wasm.Token.end{}, +r}}:
      match st:
        case Nil{}:
          h
        case Con{Dc.Wasm.Open{+hd, +before}, +outer}:
          ih(r, Con{Dc.Wasm.decode.closed(hd, List.reverse(&2, Sx.Wasm.Instr, xs)), before}, outer, h)

def VBP.decode_instrs_mono(
  f: Nat, +extra: Nat, bs: List<&2, Word(8n)>, +xs: List<&2, Sx.Wasm.Instr>, +st: List<&2, Dc.Wasm.Open>,
  +res: Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>,
  h: {Dc.Wasm.decode.instrs.go(f, bs, xs, st) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
) -> {Dc.Wasm.decode.instrs.go(Nat.add(f, extra), bs, xs, st) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  match f bs:
    case 0n _:
      VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>, res,
        {Dc.Wasm.decode.instrs.go(extra, bs, xs, st) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}, h)
    case 1n+_ Nil{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>, res,
        {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}, h)
    case 1n+(+p) Con{op, rest}:
      VBP.decode_instrs_mono.then(p, extra, xs, res, Dc.Wasm.decode.token(Word.to_nat(8n, op), rest), st, h,
        +r => +ys => +st2 => hh => VBP.decode_instrs_mono(p, extra, r, ys, st2, res, hh))

def VBP.decode_func_mono.map(
  +f: Nat, +extra: Nat, +gs: List<&2, Dc.Wasm.Locals>, +r: List<&2, Word(8n)>, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  m: Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
  em: {Dc.Wasm.decode.expr(f, r) == m : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>},
  h: {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Dc.Wasm.locals.of(gs), b}, m) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Dc.Wasm.locals.of(gs), b}, Dc.Wasm.decode.expr(Nat.add(f, extra), r)) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match m:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Dc.Wasm.Code>, res,
        {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Dc.Wasm.locals.of(gs), b}, Dc.Wasm.decode.expr(Nat.add(f, extra), r)) ==
         Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, h)
    case Some{+d}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.expr(Nat.add(f, extra), r), Some{d},
        VBP.decode_instrs_mono(f, extra, r, Nil{}, Nil{}, d, em)) :
        {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Dc.Wasm.Code, b => Dc.Wasm.Code{Dc.Wasm.locals.of(gs), b}, _) ==
         Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      h

def VBP.decode_func_mono.if(
  +f: Nat, +extra: Nat, ok: Bool, +gs: List<&2, Dc.Wasm.Locals>, +r: List<&2, Word(8n)>, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  h: {Dc.Wasm.decode.func.if(ok, gs, f, r) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.func.if(ok, gs, Nat.add(f, extra), r) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match ok:
    case False{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Dc.Wasm.Code>, res,
        {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, h)
    case True{}:
      VBP.decode_func_mono.map(f, extra, gs, r, res, Dc.Wasm.decode.expr(f, r), {==}, h)

def VBP.decode_func_mono.loc(
  +f: Nat, +extra: Nat, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  ml: Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Locals>>>,
  h: {Dc.Wasm.decode.bind(List<&2, Dc.Wasm.Locals>, Dc.Wasm.Code, ml, +gs => r => Dc.Wasm.decode.func.if(Dc.Wasm.locals.fit(gs, 0), gs, f, r)) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.bind(List<&2, Dc.Wasm.Locals>, Dc.Wasm.Code, ml, +gs => r => Dc.Wasm.decode.func.if(Dc.Wasm.locals.fit(gs, 0), gs, Nat.add(f, extra), r)) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match ml:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Dc.Wasm.Code>, res,
        {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, h)
    case Some{Dc.Wasm.Decoded{+gs, +r}}:
      VBP.decode_func_mono.if(f, extra, Dc.Wasm.locals.fit(gs, 0), gs, r, res, h)

def VBP.decode_func_mono(
  +f: Nat, +extra: Nat, +c: List<&2, Word(8n)>, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  h: {Dc.Wasm.decode.func(f, c) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.func(Nat.add(f, extra), c) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  VBP.decode_func_mono.loc(f, extra, res,
    Dc.Wasm.decode.list(~Dc.Wasm.Locals, ~(fu => b => Dc.Wasm.decode.local(b)), 0n, c), h)

def VBP.decode_code_mono.whole(
  +f: Nat, +extra: Nat, +c: List<&2, Word(8n)>, +r2: List<&2, Word(8n)>, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  mf: Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
  emf: {Dc.Wasm.decode.func(f, c) == mf : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  h: {Dc.Wasm.decode.whole(Dc.Wasm.Code, mf, r2) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(Nat.add(f, extra), c), r2) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match mf:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Dc.Wasm.Code>, res,
        {Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(Nat.add(f, extra), c), r2) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, h)
    case Some{+d}:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
        Dc.Wasm.decode.func(Nat.add(f, extra), c), Some{d},
        VBP.decode_func_mono(f, extra, c, d, emf)) :
        {Dc.Wasm.decode.whole(Dc.Wasm.Code, _, r2) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      h

def VBP.decode_code_mono.take(
  +f: Nat, +extra: Nat, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  mt: Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>,
  h: {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, mt,
        c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2)) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, mt,
        c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(Nat.add(f, extra), c), r2)) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match mt:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Dc.Wasm.Code>, res,
        {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, h)
    case Some{Dc.Wasm.Decoded{+c, +r2}}:
      VBP.decode_code_mono.whole(f, extra, c, r2, res, Dc.Wasm.decode.func(f, c), {==}, h)

def VBP.decode_code_mono.cnt(
  +f: Nat, +extra: Nat, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  mc: Maybe<&2, Dc.Wasm.Decoded<Nat>>,
  h: {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, mc,
        n => r => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r),
          c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(f, c), r2))) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Code, mc,
        n => r => Dc.Wasm.decode.bind(List<&2, Word(8n)>, Dc.Wasm.Code, Dc.Wasm.decode.take(n, r),
          c => r2 => Dc.Wasm.decode.whole(Dc.Wasm.Code, Dc.Wasm.decode.func(Nat.add(f, extra), c), r2))) ==
      Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match mc:
    case None{}:
      VBP.none_eq_some(Dc.Wasm.Decoded<Dc.Wasm.Code>, res,
        {None{} == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}, h)
    case Some{Dc.Wasm.Decoded{+n, +r}}:
      VBP.decode_code_mono.take(f, extra, res, Dc.Wasm.decode.take(n, r), h)

def VBP.decode_code_mono(
  +f: Nat, +extra: Nat, +bs: List<&2, Word(8n)>, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  h: {Dc.Wasm.decode.code(f, bs) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.code(Nat.add(f, extra), bs) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  VBP.decode_code_mono.cnt(f, extra, res, Dc.Wasm.decode.count(bs), h)

def VBP.decode_code_ge.of(
  +f1: Nat, +f2: Nat, +bs: List<&2, Word(8n)>, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  r: Sigma<Nat, d => {Nat.add(f1, d) == f2 : Nat}>,
  h: {Dc.Wasm.decode.code(f1, bs) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.code(f2, bs) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  match r:
    case Tuple{+d, e}:
      %e :
        {Dc.Wasm.decode.code(_, bs) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
      VBP.decode_code_mono(f1, d, bs, res, h)

def VBP.decode_code_ge(
  +f1: Nat, +f2: Nat, +bs: List<&2, Word(8n)>, +res: Dc.Wasm.Decoded<Dc.Wasm.Code>,
  hle: {Nat.is_le(f1, f2) == True{} : Bool},
  h: {Dc.Wasm.decode.code(f1, bs) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}
) -> {Dc.Wasm.decode.code(f2, bs) == Some{res} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>}:
  VBP.decode_code_ge.of(f1, f2, bs, res, VBP.nat_le_diff(f1, f2, hle), h)

# 3B. Section Framing & Individual Section Decode Round Trips

def VBP.uleb_nonempty.if(last: Bool, +b: U32, more: Unit -> List<&2, Word(8n)>) ->
  Sigma<Word(8n), h => Sigma<List<&2, Word(8n)>, t => {Em.Emit.uleb.if(last, b, more) == Con{h, t} : List<&2, Word(8n)>}>>:
  match last:
    case True{}:
      Tuple{Em.Emit.b(b), Tuple{Nil{}, {==}}}
    case False{}:
      Tuple{Em.Emit.b(U32.or(b, 128)), Tuple{more(Unit{}), {==}}}

def VBP.uleb_nonempty(+v: U32) ->
  Sigma<Word(8n), h => Sigma<List<&2, Word(8n)>, t => {Em.Emit.uleb(v) == Con{h, t} : List<&2, Word(8n)>}>>:
  VBP.uleb_nonempty.if(U32.is_zero(U32.shrn(v, 7n)), U32.and(v, 127), u => Em.Emit.uleb.go(4n, U32.shrn(v, 7n)))

def VBP.decode_section_cons(
  +id: U32, +h: Word(8n), +t: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>,
  +hfit: {U32.to_nat(Em.Emit.len(Word(8n), Con{h, t})) == List.length(&2, Word(8n), Con{h, t}) : Nat}
) -> {Dc.Wasm.decode.section(List.append(&2, Word(8n), Em.Emit.section(id, Con{h, t}), rest)) ==
      Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Con{h, t}}, rest}}
        : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}:
  +body = {Con{h, t} : List<&2, Word(8n)>}
  +sz = Em.Emit.len(Word(8n), body)
  +n = List.length(&2, Word(8n), body)
  +br = List.append(&2, Word(8n), body, rest)
  %Equal.sym(List<&2, Word(8n)>,
    List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.uleb(sz), body), rest),
    List.append(&2, Word(8n), Em.Emit.uleb(sz), br),
    WEP.WEP.app_assoc(Word(8n), Em.Emit.uleb(sz), body, rest)) :
    {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Section, Dc.Wasm.decode.count(_),
      m => r => Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section,
        c => Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), c}, Dc.Wasm.decode.take(m, r))) ==
     Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), body}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(sz), br)),
    Some{Dc.Wasm.Decoded{sz, br}}, WEP.WEP.uleb_round(sz, br)) :
    {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Section,
      Dc.Wasm.decode.bind(U32, Nat, _, +k => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, k), k, r)),
      m => r => Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section,
        c => Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), c}, Dc.Wasm.decode.take(m, r))) ==
     Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), body}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
  +hle = Equal.trans(Bool, Nat.is_le(n, List.length(&2, Word(8n), br)),
    Nat.is_le(n, Nat.add(n, List.length(&2, Word(8n), rest))), True{},
    Equal.cong(Nat, Bool, x => Nat.is_le(n, x), List.length(&2, Word(8n), br), Nat.add(n, List.length(&2, Word(8n), rest)),
      WEP.WEP.len_app(Word(8n), body, rest)),
    VBP.nat_le_add_r(n, List.length(&2, Word(8n), rest)))
  %Equal.sym(Bool, Dc.Wasm.has(br, sz), True{}, WEP.WEP.has_of_nat(n, sz, br, hfit, hle)) :
    {Dc.Wasm.decode.bind(Nat, Dc.Wasm.Section, Dc.Wasm.decode.count.if(_, sz, br),
      m => r => Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section,
        c => Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), c}, Dc.Wasm.decode.take(m, r))) ==
     Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), body}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
  %Equal.sym(Nat, U32.to_nat(sz), n, hfit) :
    {Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section,
      c => Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), c}, Dc.Wasm.decode.take(_, br)) ==
     Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), body}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Word(8n)>>>,
    Dc.Wasm.decode.take(n, br), Some{Dc.Wasm.Decoded{body, rest}}, WEP.WEP.take_app(body, rest)) :
    {Dc.Wasm.decode.map(List<&2, Word(8n)>, Dc.Wasm.Section,
      c => Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), c}, _) ==
     Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), body}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
  {==}

def VBP.decode_section_vec.of(
  +id: U32, +n: U32, +items: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>,
  u: Sigma<Word(8n), h => Sigma<List<&2, Word(8n)>, t => {Em.Emit.uleb(n) == Con{h, t} : List<&2, Word(8n)>}>>,
  hfit: {U32.to_nat(Em.Emit.len(Word(8n), Em.Emit.vec(n, items))) == List.length(&2, Word(8n), Em.Emit.vec(n, items)) : Nat}
) -> Sigma<Word(8n), b0 => Sigma<List<&2, Word(8n)>, bs0 =>
      Sigma<{Em.Emit.section(id, Em.Emit.vec(n, items)) == Con{b0, bs0} : List<&2, Word(8n)>}, _ =>
            {Dc.Wasm.decode.section(List.append(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items)), rest)) ==
             Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Em.Emit.vec(n, items)}, rest}}
               : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}>>>:
  match u:
    case Tuple{+h, Tuple{+t, eu}}:
      +body_eq: {Em.Emit.vec(n, items) == Con{h, List.append(&2, Word(8n), t, items)} : List<&2, Word(8n)>} =
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => Em.Emit.cat(x, items), Em.Emit.uleb(n), Con{h, t}, eu)
      +hfit2: {U32.to_nat(Em.Emit.len(Word(8n), Con{h, List.append(&2, Word(8n), t, items)})) ==
               List.length(&2, Word(8n), Con{h, List.append(&2, Word(8n), t, items)}) : Nat} =
        (%body_eq : {U32.to_nat(Em.Emit.len(Word(8n), _)) == List.length(&2, Word(8n), _) : Nat}; hfit)
      +esec: {Em.Emit.section(id, Em.Emit.vec(n, items)) ==
              Con{Em.Emit.b(id), Em.Emit.sized(Con{h, List.append(&2, Word(8n), t, items)})} : List<&2, Word(8n)>} =
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, b => Em.Emit.section(id, b),
          Em.Emit.vec(n, items), Con{h, List.append(&2, Word(8n), t, items)}, body_eq)
      +edec: {Dc.Wasm.decode.section(List.append(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items)), rest)) ==
              Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Em.Emit.vec(n, items)}, rest}}
                : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>} =
        (%Equal.sym(List<&2, Word(8n)>, Em.Emit.vec(n, items), Con{h, List.append(&2, Word(8n), t, items)}, body_eq) :
           {Dc.Wasm.decode.section(List.append(&2, Word(8n), Em.Emit.section(id, _), rest)) ==
            Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), _}, rest}}
              : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>};
         VBP.decode_section_cons(id, h, List.append(&2, Word(8n), t, items), rest, hfit2))
      Tuple{Em.Emit.b(id), Tuple{Em.Emit.sized(Con{h, List.append(&2, Word(8n), t, items)}), Tuple{esec, edec}}}

def VBP.decode_section_vec(
  +id: U32, +n: U32, +items: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>,
  hfit: {U32.to_nat(Em.Emit.len(Word(8n), Em.Emit.vec(n, items))) == List.length(&2, Word(8n), Em.Emit.vec(n, items)) : Nat}
) -> Sigma<Word(8n), b0 => Sigma<List<&2, Word(8n)>, bs0 =>
      Sigma<{Em.Emit.section(id, Em.Emit.vec(n, items)) == Con{b0, bs0} : List<&2, Word(8n)>}, _ =>
            {Dc.Wasm.decode.section(List.append(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items)), rest)) ==
             Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Em.Emit.vec(n, items)}, rest}}
               : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}>>>:
  VBP.decode_section_vec.of(id, n, items, rest, VBP.uleb_nonempty(n), hfit)

def VBP.decode_sections_step(
  +f: Nat, +b0: Word(8n), +bs0: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>, +sec: Dc.Wasm.Section,
  hsec: {Dc.Wasm.decode.section(List.append(&2, Word(8n), Con{b0, bs0}, rest)) ==
         Some{Dc.Wasm.Decoded{sec, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
) -> {Dc.Wasm.decode.sections(1n+f, List.append(&2, Word(8n), Con{b0, bs0}, rest)) ==
      Dc.Wasm.decode.sections.cons(sec, Dc.Wasm.decode.sections(f, rest)) : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>,
    Dc.Wasm.decode.section(Con{b0, List.append(&2, Word(8n), bs0, rest)}),
    Some{Dc.Wasm.Decoded{sec, rest}}, hsec) :
    {Dc.Wasm.decode.sections.got(_, r => Dc.Wasm.decode.sections(f, r)) ==
     Dc.Wasm.decode.sections.cons(sec, Dc.Wasm.decode.sections(f, rest)) : Maybe<&2, List<&2, Dc.Wasm.Section>>}
  {==}

def VBP.decode_sections_step_sec(
  +f: Nat, +s: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>, +sec: Dc.Wasm.Section,
  +b0: Word(8n), +bs0: List<&2, Word(8n)>,
  +es: {s == Con{b0, bs0} : List<&2, Word(8n)>},
  hsec: {Dc.Wasm.decode.section(List.append(&2, Word(8n), s, rest)) ==
         Some{Dc.Wasm.Decoded{sec, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}
) -> {Dc.Wasm.decode.sections(1n+f, List.append(&2, Word(8n), s, rest)) ==
      Dc.Wasm.decode.sections.cons(sec, Dc.Wasm.decode.sections(f, rest)) : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  %Equal.sym(List<&2, Word(8n)>, s, Con{b0, bs0}, es) :
    {Dc.Wasm.decode.sections(1n+f, List.append(&2, Word(8n), _, rest)) ==
     Dc.Wasm.decode.sections.cons(sec, Dc.Wasm.decode.sections(f, rest)) : Maybe<&2, List<&2, Dc.Wasm.Section>>}
  +h2: {Dc.Wasm.decode.section(List.append(&2, Word(8n), Con{b0, bs0}, rest)) ==
        Some{Dc.Wasm.Decoded{sec, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>} =
    (%es : {Dc.Wasm.decode.section(List.append(&2, Word(8n), _, rest)) == Some{Dc.Wasm.Decoded{sec, rest}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}; hsec)
  VBP.decode_sections_step(f, b0, bs0, rest, sec, h2)


# 3C. Individual Section Decode Round Trips & Linked Module Decode
# ----------------------------------------------------------------

def VBP.len_app_le_l(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>) ->
  {Nat.is_le(List.length(&2, A, xs), List.length(&2, A, List.append(&2, A, xs, ys))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, A, List.append(&2, A, xs, ys)),
    Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)), WEP.WEP.len_app(A, xs, ys)) :
    {Nat.is_le(List.length(&2, A, xs), _) == True{} : Bool}
  VBP.nat_le_add_r(List.length(&2, A, xs), List.length(&2, A, ys))

def VBP.len_app_le_r(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>) ->
  {Nat.is_le(List.length(&2, A, ys), List.length(&2, A, List.append(&2, A, xs, ys))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, A, List.append(&2, A, xs, ys)),
    Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)), WEP.WEP.len_app(A, xs, ys)) :
    {Nat.is_le(List.length(&2, A, ys), _) == True{} : Bool}
  VBP.nat_le_add_l(List.length(&2, A, xs), List.length(&2, A, ys))

def VBP.u32_fit_to_emit_len(-A: Data, +xs: List<&2, A>,
  h: {U32.to_nat(U32.from_nat(List.length(&2, A, xs))) == List.length(&2, A, xs) : Nat}
) -> {U32.to_nat(Em.Emit.len(A, xs)) == List.length(&2, A, xs) : Nat}:
  %Equal.sym(U32, Em.Emit.len(A, xs), U32.from_nat(List.length(&2, A, xs)), VBP.emit_len_eq(A, xs)) :
    {U32.to_nat(_) == List.length(&2, A, xs) : Nat}
  h

def VBP.u32_fit_from_emit_len(-A: Data, +xs: List<&2, A>,
  h: {U32.to_nat(Em.Emit.len(A, xs)) == List.length(&2, A, xs) : Nat}
) -> {U32.to_nat(U32.from_nat(List.length(&2, A, xs))) == List.length(&2, A, xs) : Nat}:
  %VBP.emit_len_eq(A, xs) :
    {U32.to_nat(_) == List.length(&2, A, xs) : Nat}
  h

def VBP.u32_nonzero_of_succ.of(+w: Word(32n), +p: Nat,
  h: {Word.to_nat(32n, w) == 1n+p : Nat},
  z: Bool, ez: {Cmp.is_eq(Word.cmp(32n, w, Word.zero(32n))) == z : Bool}
) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      +ew = RP.RP.word_eq_zero(32n, w, ez)
      +e0: {0n == 1n+p : Nat} = (%ew : {Word.to_nat(32n, _) == 1n+p : Nat}; h)
      VBP.ft({True{} == False{} : Bool},
        Equal.sym(Bool, True{}, False{},
          Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+p, e0)))

def VBP.u32_nonzero_of_succ(u: U32, +p: Nat,
  h: {U32.to_nat(u) == 1n+p : Nat}
) -> {U32.is_zero(u) == False{} : Bool}:
  match u:
    case U32{+w}:
      VBP.u32_nonzero_of_succ.of(w, p, h, Cmp.is_eq(Word.cmp(32n, w, Word.zero(32n))), {==})

def VBP.len_repeat_byte(k: Nat, +b: Word(8n)) ->
  {List.length(&2, Word(8n), Em.Emit.repeat_byte(k, b)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Word(8n), Em.Emit.repeat_byte(p, b)), p,
        VBP.len_repeat_byte(p, b))

def VBP.len_bir_types_ge(k: Nat, +cur: Nat) ->
  {Nat.is_le(k, List.length(&2, Word(8n), Em.Emit.bir_types.go(k, cur))) == True{} : Bool}:
  match k:
    case 0n:
      VBP.nat_le_zero(List.length(&2, Word(8n), Em.Emit.bir_types.go(0n, cur)))
    case 1n+(+m):
      +ft = Em.Emit.functype(Em.Emit.repeat_byte(cur, Em.Emit.b(126)), [Em.Emit.b(126)])
      +tail = Em.Emit.bir_types.go(m, 1n+cur)
      +h1 = VBP.len_bir_types_ge(m, 1n+cur)
      +h2 = VBP.len_app_le_r(Word(8n), Em.Emit.cat(Em.Emit.sized(Em.Emit.repeat_byte(cur, Em.Emit.b(126))), Em.Emit.sized([Em.Emit.b(126)])), tail)
      VBP.nat_le_trans(m, List.length(&2, Word(8n), tail),
        List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.sized(Em.Emit.repeat_byte(cur, Em.Emit.b(126))), Em.Emit.sized([Em.Emit.b(126)])), tail)),
        h1, h2)

def VBP.len_map_uleb_ge(ts: List<&2, U32>) ->
  {Nat.is_le(List.length(&2, U32, ts), List.length(&2, Word(8n), Em.Emit.concat(Em.Emit.map_uleb(ts)))) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +u = Em.Emit.uleb(x)
      +r = Em.Emit.concat(Em.Emit.map_uleb(rest))
      %Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), u, r)),
        Nat.add(List.length(&2, Word(8n), u), List.length(&2, Word(8n), r)), WEP.WEP.len_app(Word(8n), u, r)) :
        {Nat.is_le(1n+List.length(&2, U32, rest), _) == True{} : Bool}
      WEP.WEP.nat_le_add_both(1n, List.length(&2, Word(8n), u),
        List.length(&2, U32, rest), List.length(&2, Word(8n), r),
        WEP.WEP.uleb_len_ge1(x), VBP.len_map_uleb_ge(rest))

def VBP.len_ref_exprs_ge(fns: List<&2, U32>) ->
  {Nat.is_le(List.length(&2, U32, fns), List.length(&2, Word(8n), ET.EmitTable.ref_func_exprs(fns))) == True{} : Bool}:
  match fns:
    case Nil{}:
      {==}
    case Con{+fn_idx, +rest}:
      +tail = ET.EmitTable.ref_func_exprs(rest)
      VBP.nat_le_trans(List.length(&2, U32, rest), List.length(&2, Word(8n), tail),
        List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.uleb(fn_idx), [Em.Emit.b(11)]), tail)),
        VBP.len_ref_exprs_ge(rest),
        VBP.len_app_le_r(Word(8n), Em.Emit.cat(Em.Emit.uleb(fn_idx), [Em.Emit.b(11)]), tail))

# --- Type Section Decode ---

def VBP.spec_bir_types(k: Nat, +cur: Nat) -> List<&2, Sx.Wasm.Functype>:
  match k:
    case 0n:
      []
    case 1n+m:
      Con{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, VBP.spec_bir_types(m, 1n+cur)}

def VBP.linked_types(extra_arity: Nat) -> List<&2, Sx.Wasm.Functype>:
  List.append(&2, Sx.Wasm.Functype, RP.RP.base_types(), VBP.spec_bir_types(extra_arity, 4n))

def VBP.i64_params_round(k: Nat, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, k,
     List.append(&2, Word(8n), Em.Emit.repeat_byte(k, Em.Emit.b(126)), rest)) ==
   Some{Dc.Wasm.Decoded{EMP.EMP.repeat_i64(k), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>,
        Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, p,
          List.append(&2, Word(8n), Em.Emit.repeat_byte(p, Em.Emit.b(126)), rest)),
        Some{Dc.Wasm.Decoded{EMP.EMP.repeat_i64(p), rest}},
        VBP.i64_params_round(p, rest)) :
        {Dc.Wasm.decode.cons(Sx.Wasm.Valtype, VBP.i64(), _) ==
         Some{Dc.Wasm.Decoded{Con{VBP.i64(), EMP.EMP.repeat_i64(p)}, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>}
      {==}

def VBP.decode_functype_i64(
  +cur: Nat, +rest: List<&2, Word(8n)>,
  +hfit: {U32.to_nat(U32.from_nat(cur)) == cur : Nat}
) -> {Dc.Wasm.decode.rectype(
        List.append(&2, Word(8n), Em.Emit.functype(Em.Emit.repeat_byte(cur, Em.Emit.b(126)), [Em.Emit.b(126)]), rest)) ==
      Some{Dc.Wasm.Decoded{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, rest}}
        : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>}:
  +ps = Em.Emit.repeat_byte(cur, Em.Emit.b(126))
  +res_b = {[Em.Emit.b(1), Em.Emit.b(126)] : List<&2, Word(8n)>}
  +rs = List.append(&2, Word(8n), res_b, rest)
  +pr = List.append(&2, Word(8n), ps, rs)
  +u = Em.Emit.len(Word(8n), ps)
  +el = VBP.len_repeat_byte(cur, Em.Emit.b(126))
  +eu = Equal.trans(U32, u, U32.from_nat(List.length(&2, Word(8n), ps)), U32.from_nat(cur),
    VBP.emit_len_eq(Word(8n), ps),
    Equal.cong(Nat, U32, x => U32.from_nat(x), List.length(&2, Word(8n), ps), cur, el))
  +hfit_u = Equal.trans(Nat, U32.to_nat(u), U32.to_nat(U32.from_nat(cur)), cur,
    Equal.cong(U32, Nat, x => U32.to_nat(x), u, U32.from_nat(cur), eu), hfit)
  +eassoc = Equal.trans(List<&2, Word(8n)>,
    List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.sized(ps), res_b), rest),
    List.append(&2, Word(8n), Em.Emit.sized(ps), rs),
    List.append(&2, Word(8n), Em.Emit.uleb(u), pr),
    WEP.WEP.app_assoc(Word(8n), Em.Emit.sized(ps), res_b, rest),
    WEP.WEP.app_assoc(Word(8n), Em.Emit.uleb(u), ps, rs))
  %Equal.sym(List<&2, Word(8n)>,
    List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.sized(ps), res_b), rest),
    List.append(&2, Word(8n), Em.Emit.uleb(u), pr), eassoc) :
    {Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
       Dc.Wasm.decode.list(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, _),
       p0 => r0 => Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
         r1 => Sx.Wasm.Functype{p0, r1},
         Dc.Wasm.decode.list(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, r0))) ==
     Some{Dc.Wasm.Decoded{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(u), pr)),
    Some{Dc.Wasm.Decoded{u, pr}}, WEP.WEP.uleb_round(u, pr)) :
    {Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
       Dc.Wasm.decode.bind(Nat, List<&2, Sx.Wasm.Valtype>,
         Dc.Wasm.decode.bind(U32, Nat, _, +c2 => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, c2), c2, r)),
         n => r => Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, n, r)),
       p0 => r0 => Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
         r1 => Sx.Wasm.Functype{p0, r1},
         Dc.Wasm.decode.list(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, r0))) ==
     Some{Dc.Wasm.Decoded{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>}
  +hle = VBP.nat_le_trans(cur, List.length(&2, Word(8n), ps), List.length(&2, Word(8n), pr),
    VBP.nat_le_of_eq(cur, List.length(&2, Word(8n), ps), Equal.sym(Nat, List.length(&2, Word(8n), ps), cur, el)),
    VBP.len_app_le_l(Word(8n), ps, rs))
  %Equal.sym(Bool, Dc.Wasm.has(pr, u), True{}, WEP.WEP.has_of_nat(cur, u, pr, hfit_u, hle)) :
    {Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
       Dc.Wasm.decode.bind(Nat, List<&2, Sx.Wasm.Valtype>, Dc.Wasm.decode.count.if(_, u, pr),
         n => r => Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, n, r)),
       p0 => r0 => Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
         r1 => Sx.Wasm.Functype{p0, r1},
         Dc.Wasm.decode.list(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, r0))) ==
     Some{Dc.Wasm.Decoded{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>}
  %Equal.sym(Nat, U32.to_nat(u), cur, hfit_u) :
    {Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
       Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, _, pr),
       p0 => r0 => Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
         r1 => Sx.Wasm.Functype{p0, r1},
         Dc.Wasm.decode.list(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, r0))) ==
     Some{Dc.Wasm.Decoded{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>,
    Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, cur, pr),
    Some{Dc.Wasm.Decoded{EMP.EMP.repeat_i64(cur), rs}},
    VBP.i64_params_round(cur, rs)) :
    {Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype, _,
       p0 => r0 => Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
         r1 => Sx.Wasm.Functype{p0, r1},
         Dc.Wasm.decode.list(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, r0))) ==
     Some{Dc.Wasm.Decoded{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>}
  %Equal.sym(Bool, Dc.Wasm.has(rest, 0), True{}, WEP.WEP.has_of_zero(rest, 0, {==})) :
    {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Valtype>, Sx.Wasm.Functype,
       r1 => Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), r1},
       Dc.Wasm.decode.bind(Nat, List<&2, Sx.Wasm.Valtype>,
         Dc.Wasm.decode.count.if(_, 1, Con{Em.Emit.b(126), rest}),
         n => r => Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(f => b => Dc.Wasm.decode.valtype(b)), 0n, n, r))) ==
     Some{Dc.Wasm.Decoded{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>}
  {==}

def VBP.decode_bir_types(
  k: Nat, +cur: Nat, +fu: Nat, +rest: List<&2, Word(8n)>,
  +hfit: {U32.to_nat(U32.from_nat(Nat.add(cur, k))) == Nat.add(cur, k) : Nat}
) -> {Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, k,
        List.append(&2, Word(8n), Em.Emit.bir_types.go(k, cur), rest)) ==
      Some{Dc.Wasm.Decoded{VBP.spec_bir_types(k, cur), rest}}
        : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>}:
  match k:
    case 0n:
      {==}
    case 1n+(+m):
      +ft = Em.Emit.functype(Em.Emit.repeat_byte(cur, Em.Emit.b(126)), [Em.Emit.b(126)])
      +tail = List.append(&2, Word(8n), Em.Emit.bir_types.go(m, 1n+cur), rest)
      +hfit_cur = VBP.u32_fit_le(cur, Nat.add(cur, 1n+m), VBP.nat_le_add_r(cur, 1n+m), hfit)
      +hfit_next: {U32.to_nat(U32.from_nat(Nat.add(1n+cur, m))) == Nat.add(1n+cur, m) : Nat} =
        (%WEP.WEP.nat_add_succ(cur, m) : {U32.to_nat(U32.from_nat(_)) == _ : Nat}; hfit)
      %Equal.sym(List<&2, Word(8n)>,
        List.append(&2, Word(8n), List.append(&2, Word(8n), ft, Em.Emit.bir_types.go(m, 1n+cur)), rest),
        List.append(&2, Word(8n), ft, tail),
        WEP.WEP.app_assoc(Word(8n), ft, Em.Emit.bir_types.go(m, 1n+cur), rest)) :
        {Dc.Wasm.decode.bind(Sx.Wasm.Functype, List<&2, Sx.Wasm.Functype>, Dc.Wasm.decode.rectype(_),
           x => r => Dc.Wasm.decode.cons(Sx.Wasm.Functype, x,
             Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, m, r))) ==
         Some{Dc.Wasm.Decoded{Con{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, VBP.spec_bir_types(m, 1n+cur)}, rest}}
           : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Functype>>,
        Dc.Wasm.decode.rectype(List.append(&2, Word(8n), ft, tail)),
        Some{Dc.Wasm.Decoded{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, tail}},
        VBP.decode_functype_i64(cur, tail, hfit_cur)) :
        {Dc.Wasm.decode.bind(Sx.Wasm.Functype, List<&2, Sx.Wasm.Functype>, _,
           x => r => Dc.Wasm.decode.cons(Sx.Wasm.Functype, x,
             Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, m, r))) ==
         Some{Dc.Wasm.Decoded{Con{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, VBP.spec_bir_types(m, 1n+cur)}, rest}}
           : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>,
        Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, m, tail),
        Some{Dc.Wasm.Decoded{VBP.spec_bir_types(m, 1n+cur), rest}},
        VBP.decode_bir_types(m, 1n+cur, fu, rest, hfit_next)) :
        {Dc.Wasm.decode.cons(Sx.Wasm.Functype, Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, _) ==
         Some{Dc.Wasm.Decoded{Con{Sx.Wasm.Functype{EMP.EMP.repeat_i64(cur), [VBP.i64()]}, VBP.spec_bir_types(m, 1n+cur)}, rest}}
           : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>}
      {==}

def VBP.type_section_items(+extra_arity: Nat) -> List<&2, Word(8n)>:
  +t0 = Em.Emit.functype([Em.Emit.b(127)], [Em.Emit.b(127)])
  +t1 = Em.Emit.functype([Em.Emit.b(127), Em.Emit.b(127)], [Em.Emit.b(127)])
  Em.Emit.cat(t0, Em.Emit.cat(t1, Em.Emit.bir_types.go(4n+extra_arity, 0n)))

def VBP.type_section_body(+extra_arity: Nat) -> List<&2, Word(8n)>:
  Em.Emit.vec(U32.from_nat(6n+extra_arity), VBP.type_section_items(extra_arity))

def VBP.len_type_items_ge(+extra_arity: Nat) ->
  {Nat.is_le(6n+extra_arity, List.length(&2, Word(8n), VBP.type_section_items(extra_arity))) == True{} : Bool}:
  VBP.nat_le_trans(extra_arity, List.length(&2, Word(8n), Em.Emit.bir_types.go(4n+extra_arity, 0n)),
    5n+List.length(&2, Word(8n), Em.Emit.bir_types.go(4n+extra_arity, 0n)),
    VBP.nat_le_trans(extra_arity, 4n+extra_arity,
      List.length(&2, Word(8n), Em.Emit.bir_types.go(4n+extra_arity, 0n)),
      VBP.nat_le_add_l(4n, extra_arity),
      VBP.len_bir_types_ge(4n+extra_arity, 0n)),
    VBP.nat_le_add_l(5n, List.length(&2, Word(8n), Em.Emit.bir_types.go(4n+extra_arity, 0n))))

def VBP.decode_type_section_part(
  +extra_arity: Nat,
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), VBP.type_section_body(extra_arity)))) ==
          List.length(&2, Word(8n), VBP.type_section_body(extra_arity)) : Nat}
) -> {Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)),
        Some{VBP.type_section_body(extra_arity)}) ==
      Some{VBP.linked_types(extra_arity)} : Maybe<&2, List<&2, Sx.Wasm.Functype>>}:
  +items = VBP.type_section_items(extra_arity)
  +u = U32.from_nat(6n+extra_arity)
  +body = VBP.type_section_body(extra_arity)
  +fu: Nat = 1n+List.length(&2, Word(8n), body)
  +hle_items = VBP.len_type_items_ge(extra_arity)
  +hle_body = VBP.nat_le_trans(6n+extra_arity, List.length(&2, Word(8n), items), List.length(&2, Word(8n), body),
    hle_items, VBP.len_app_le_r(Word(8n), Em.Emit.uleb(u), items))
  +hfit_6 = VBP.u32_fit_le(6n+extra_arity, List.length(&2, Word(8n), body), hle_body, hfit)
  +hfit_4 = VBP.u32_fit_le(4n+extra_arity, 6n+extra_arity,
    VBP.nat_le_trans(4n+extra_arity, 5n+extra_arity, 6n+extra_arity,
      VBP.nat_le_succ(4n+extra_arity), VBP.nat_le_succ(5n+extra_arity)), hfit_6)
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(u), items)),
    Some{Dc.Wasm.Decoded{u, items}}, WEP.WEP.uleb_round(u, items)) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Functype>,
      Dc.Wasm.decode.bind(Nat, List<&2, Sx.Wasm.Functype>,
        Dc.Wasm.decode.bind(U32, Nat, _, +c2 => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, c2), c2, r)),
        n => r => Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, n, r))) ==
     Some{VBP.linked_types(extra_arity)} : Maybe<&2, List<&2, Sx.Wasm.Functype>>}
  %Equal.sym(Bool, Dc.Wasm.has(items, u), True{}, WEP.WEP.has_of_nat(6n+extra_arity, u, items, hfit_6, hle_items)) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Functype>,
      Dc.Wasm.decode.bind(Nat, List<&2, Sx.Wasm.Functype>, Dc.Wasm.decode.count.if(_, u, items),
        n => r => Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, n, r))) ==
     Some{VBP.linked_types(extra_arity)} : Maybe<&2, List<&2, Sx.Wasm.Functype>>}
  %Equal.sym(Nat, U32.to_nat(u), 6n+extra_arity, hfit_6) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Functype>,
      Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, _, items)) ==
     Some{VBP.linked_types(extra_arity)} : Maybe<&2, List<&2, Sx.Wasm.Functype>>}
  +ebir = VBP.decode_bir_types(4n+extra_arity, 0n, fu, Nil{}, hfit_4)
  +ebir2: {Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, 4n+extra_arity, Em.Emit.bir_types.go(4n+extra_arity, 0n)) ==
           Some{Dc.Wasm.Decoded{VBP.spec_bir_types(4n+extra_arity, 0n), Nil{}}}
             : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>} =
    (%WEP.WEP.app_nil(Word(8n), Em.Emit.bir_types.go(4n+extra_arity, 0n)) :
       {Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, 4n+extra_arity, _) ==
        Some{Dc.Wasm.Decoded{VBP.spec_bir_types(4n+extra_arity, 0n), Nil{}}}
          : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>}; ebir)
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Functype>>>,
    Dc.Wasm.decode.items(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), fu, 4n+extra_arity, Em.Emit.bir_types.go(4n+extra_arity, 0n)),
    Some{Dc.Wasm.Decoded{VBP.spec_bir_types(4n+extra_arity, 0n), Nil{}}}, ebir2) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Functype>,
      Dc.Wasm.decode.cons(Sx.Wasm.Functype, RP.RP.ft_i32_1(),
      Dc.Wasm.decode.cons(Sx.Wasm.Functype, RP.RP.ft_i32_2(), _))) ==
     Some{VBP.linked_types(extra_arity)} : Maybe<&2, List<&2, Sx.Wasm.Functype>>}
  {==}

# --- Func Section Decode ---

def VBP.decode_items_u32_fu.bind(
  p: Nat, +fu: Nat, m: Maybe<&2, Dc.Wasm.Decoded<U32>>,
  ih: @+r: List<&2, Word(8n)> ->
      {Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, p, r) ==
       Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, p, r)
         : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
) -> {Dc.Wasm.decode.bind(U32, List<&2, U32>, m,
        x => r => Dc.Wasm.decode.cons(U32, x, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, p, r))) ==
      Dc.Wasm.decode.bind(U32, List<&2, U32>, m,
        x => r => Dc.Wasm.decode.cons(U32, x, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, p, r)))
        : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}:
  match m:
    case None{}:
      {==}
    case Some{Dc.Wasm.Decoded{+x, +r}}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>,
        mm => Dc.Wasm.decode.cons(U32, x, mm),
        Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, p, r),
        Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, p, r),
        ih(r))

def VBP.decode_items_u32_fu(
  n: Nat, +fu: Nat, +bs: List<&2, Word(8n)>
) -> {Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, n, bs) ==
      Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), 0n, n, bs)
        : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      VBP.decode_items_u32_fu.bind(p, fu, Dc.Wasm.decode.u32(bs), +r => VBP.decode_items_u32_fu(p, fu, r))

def VBP.func_indices_round(ts: List<&2, U32>, +fu: Nat, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, List.length(&2, U32, ts),
     List.append(&2, Word(8n), Em.Emit.concat(Em.Emit.map_uleb(ts)), rest)) ==
   Some{Dc.Wasm.Decoded{ts, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+x, +tail}:
      +tail_bytes = List.append(&2, Word(8n), Em.Emit.concat(Em.Emit.map_uleb(tail)), rest)
      %Equal.sym(List<&2, Word(8n)>,
        List.append(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.uleb(x), Em.Emit.concat(Em.Emit.map_uleb(tail))), rest),
        List.append(&2, Word(8n), Em.Emit.uleb(x), tail_bytes),
        WEP.WEP.app_assoc(Word(8n), Em.Emit.uleb(x), Em.Emit.concat(Em.Emit.map_uleb(tail)), rest)) :
        {Dc.Wasm.decode.bind(U32, List<&2, U32>, Dc.Wasm.decode.u32(_),
           h => r => Dc.Wasm.decode.cons(U32, h, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, List.length(&2, U32, tail), r))) ==
         Some{Dc.Wasm.Decoded{Con{x, tail}, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
        Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(x), tail_bytes)),
        Some{Dc.Wasm.Decoded{x, tail_bytes}},
        WEP.WEP.uleb_round(x, tail_bytes)) :
        {Dc.Wasm.decode.bind(U32, List<&2, U32>, _,
           h => r => Dc.Wasm.decode.cons(U32, h, Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, List.length(&2, U32, tail), r))) ==
         Some{Dc.Wasm.Decoded{Con{x, tail}, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>,
        Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, List.length(&2, U32, tail), tail_bytes),
        Some{Dc.Wasm.Decoded{tail, rest}},
        VBP.func_indices_round(tail, fu, rest)) :
        {Dc.Wasm.decode.cons(U32, x, _) == Some{Dc.Wasm.Decoded{Con{x, tail}, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      {==}

def VBP.func_section_body(+ts: List<&2, U32>) -> List<&2, Word(8n)>:
  Em.Emit.vec(Em.Emit.len(U32, ts), Em.Emit.concat(Em.Emit.map_uleb(ts)))

def VBP.decode_func_section_part(
  +ts: List<&2, U32>,
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), VBP.func_section_body(ts)))) ==
          List.length(&2, Word(8n), VBP.func_section_body(ts)) : Nat}
) -> {Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{VBP.func_section_body(ts)}) ==
      Some{ts} : Maybe<&2, List<&2, U32>>}:
  +items = Em.Emit.concat(Em.Emit.map_uleb(ts))
  +u = Em.Emit.len(U32, ts)
  +body = VBP.func_section_body(ts)
  +n = List.length(&2, U32, ts)
  +fu: Nat = 1n+List.length(&2, Word(8n), body)
  +hle_items = VBP.len_map_uleb_ge(ts)
  +hle_body = VBP.nat_le_trans(n, List.length(&2, Word(8n), items), List.length(&2, Word(8n), body),
    hle_items, VBP.len_app_le_r(Word(8n), Em.Emit.uleb(u), items))
  +hfit_n = VBP.u32_fit_to_emit_len(U32, ts, VBP.u32_fit_le(n, List.length(&2, Word(8n), body), hle_body, hfit))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(u), items)),
    Some{Dc.Wasm.Decoded{u, items}}, WEP.WEP.uleb_round(u, items)) :
    {Dc.Wasm.decode.done(List<&2, U32>,
      Dc.Wasm.decode.bind(Nat, List<&2, U32>,
        Dc.Wasm.decode.bind(U32, Nat, _, +c2 => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, c2), c2, r)),
        k => r => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, k, r))) ==
     Some{ts} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Bool, Dc.Wasm.has(items, u), True{}, WEP.WEP.has_of_nat(n, u, items, hfit_n, hle_items)) :
    {Dc.Wasm.decode.done(List<&2, U32>,
      Dc.Wasm.decode.bind(Nat, List<&2, U32>, Dc.Wasm.decode.count.if(_, u, items),
        k => r => Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, k, r))) ==
     Some{ts} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Nat, U32.to_nat(u), n, hfit_n) :
    {Dc.Wasm.decode.done(List<&2, U32>,
      Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, _, items)) ==
     Some{ts} : Maybe<&2, List<&2, U32>>}
  +er: {Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, n, items) ==
        Some{Dc.Wasm.Decoded{ts, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>} =
    (%WEP.WEP.app_nil(Word(8n), items) :
       {Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, n, _) ==
        Some{Dc.Wasm.Decoded{ts, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>};
     VBP.func_indices_round(ts, fu, Nil{}))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>,
    Dc.Wasm.decode.items(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), fu, n, items),
    Some{Dc.Wasm.Decoded{ts, Nil{}}}, er) :
    {Dc.Wasm.decode.done(List<&2, U32>, _) == Some{ts} : Maybe<&2, List<&2, U32>>}
  {==}


# --- Table, Memory, Global, Export, Elem Section Decodes ---

def VBP.closure_table(n: U32) -> Sx.Wasm.Table:
  Sx.Wasm.Table{
    Sx.Wasm.Tabletype{
      Sx.Wasm.Addrtype.i32{},
      Sx.Wasm.Limits{Em.Emit.u32_to_w64(n), None{}},
      True{},
      Sx.Wasm.Heaptype.idx{4}
    },
    [Sx.Wasm.Instr.ref_null{Sx.Wasm.Heaptype.idx{4}}]
  }

def VBP.table_section_body(n: U32) -> List<&2, Word(8n)>:
  Em.Emit.vec(1, Em.Emit.cat([Em.Emit.b(99), Em.Emit.b(4), Em.Emit.b(0)], Em.Emit.uleb(n)))

def VBP.decode_table_section_part(+n: U32) ->
  {Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Some{VBP.table_section_body(n)}) ==
   Some{[VBP.closure_table(n)]} : Maybe<&2, List<&2, Sx.Wasm.Table>>}:
  +body = VBP.table_section_body(n)
  +fu: Nat = 1n+List.length(&2, Word(8n), body)
  +item = {Con{Em.Emit.b(99), Con{Em.Emit.b(4), Con{Em.Emit.b(0), Em.Emit.uleb(n)}}} : List<&2, Word(8n)>}
  +et: {Dc.Wasm.decode.table(fu, item) == Some{Dc.Wasm.Decoded{VBP.closure_table(n), Nil{}}}
        : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Table>>} =
    (%WEP.WEP.app_nil(Word(8n), Em.Emit.uleb(n)) :
       {Dc.Wasm.decode.table(fu, Con{Em.Emit.b(99), Con{Em.Emit.b(4), Con{Em.Emit.b(0), _}}}) ==
        Some{Dc.Wasm.Decoded{VBP.closure_table(n), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Table>>};
     ETP.ETP.table_entry_round(fu, n, Nil{}))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Table>>,
    Dc.Wasm.decode.table(fu, item),
    Some{Dc.Wasm.Decoded{VBP.closure_table(n), Nil{}}}, et) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Table>,
      Dc.Wasm.decode.bind(Sx.Wasm.Table, List<&2, Sx.Wasm.Table>, _,
        x => r => Dc.Wasm.decode.cons(Sx.Wasm.Table, x, Some{Dc.Wasm.Decoded{Nil{}, r}}))) ==
     Some{[VBP.closure_table(n)]} : Maybe<&2, List<&2, Sx.Wasm.Table>>}
  {==}

def VBP.linked_mem(min_pages: U32) -> Sx.Wasm.Memtype:
  Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{Em.Emit.u32_to_w64(min_pages), None{}}}

def VBP.memory_section_body(min_pages: U32) -> List<&2, Word(8n)>:
  Em.Emit.vec(1, Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)})

def VBP.decode_memory_section_part(+min_pages: U32) ->
  {Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{VBP.memory_section_body(min_pages)}) ==
   Some{[VBP.linked_mem(min_pages)]} : Maybe<&2, List<&2, Sx.Wasm.Memtype>>}:
  +em: {Dc.Wasm.decode.memtype(Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)}) ==
        Some{Dc.Wasm.Decoded{VBP.linked_mem(min_pages), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Memtype>>} =
    (%WEP.WEP.app_nil(Word(8n), Em.Emit.uleb(min_pages)) :
       {Dc.Wasm.decode.memtype(Con{Em.Emit.b(0), _}) ==
        Some{Dc.Wasm.Decoded{VBP.linked_mem(min_pages), Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Memtype>>};
     EMP.EMP.memtype_round(min_pages, Nil{}))
  %Equal.sym(Bool, Dc.Wasm.has(Em.Emit.uleb(min_pages), 0), True{}, WEP.WEP.has_of_zero(Em.Emit.uleb(min_pages), 0, {==})) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Memtype>,
      Dc.Wasm.decode.bind(Nat, List<&2, Sx.Wasm.Memtype>,
        Dc.Wasm.decode.count.if(_, 1, Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)}),
        k => r => Dc.Wasm.decode.items(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)),
          1n+List.length(&2, Word(8n), VBP.memory_section_body(min_pages)), k, r))) ==
     Some{[VBP.linked_mem(min_pages)]} : Maybe<&2, List<&2, Sx.Wasm.Memtype>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Memtype>>,
    Dc.Wasm.decode.memtype(Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)}),
    Some{Dc.Wasm.Decoded{VBP.linked_mem(min_pages), Nil{}}}, em) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Memtype>,
      Dc.Wasm.decode.bind(Sx.Wasm.Memtype, List<&2, Sx.Wasm.Memtype>, _,
        x => r => Dc.Wasm.decode.cons(Sx.Wasm.Memtype, x, Some{Dc.Wasm.Decoded{Nil{}, r}}))) ==
     Some{[VBP.linked_mem(min_pages)]} : Maybe<&2, List<&2, Sx.Wasm.Memtype>>}
  {==}

def VBP.linked_globals(min_pages: U32) -> List<&2, Sx.Wasm.Global>:
  [
    Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, VBP.i64()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Em.Emit.u32_to_w64(65536)}}]},
    Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, VBP.i64()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Em.Emit.u32_to_w64(U32.shln(min_pages, 16n))}}]},
    Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, VBP.i64()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}]},
    Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, VBP.i32()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}
  ]

def VBP.global_section_body(min_pages: U32) -> List<&2, Word(8n)>:
  +g0 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(65536)), [Em.Emit.b(11)]))
  +g1 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)],
    Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(U32.shln(min_pages, 16n))), [Em.Emit.b(11)]))
  +g2 = {[Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
  +g3 = {[Em.Emit.b(127), Em.Emit.b(1), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
  Em.Emit.vec(4, Em.Emit.cat(g0, Em.Emit.cat(g1, Em.Emit.cat(g2, g3))))

def VBP.decode_global_section_part(+min_pages: U32) ->
  {Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}) ==
   Some{VBP.linked_globals(min_pages)} : Maybe<&2, List<&2, Sx.Wasm.Global>>}:
  +w1 = Em.Emit.u32_to_w64(U32.shln(min_pages, 16n))
  +g23 = {[Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11),
           Em.Emit.b(127), Em.Emit.b(1), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
  +g1_raw = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(w1), [Em.Emit.b(11)]))
  +rest1 = List.append(&2, Word(8n), g1_raw, g23)
  +fu_tail = List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.sleb64(w1), [Em.Emit.b(11)]), g23))
  +f: Nat = 10n+fu_tail
  +eg1_assoc = WEP.WEP.app_assoc(Word(8n), Em.Emit.sleb64(w1), [Em.Emit.b(11)], g23)
  +eg1: {Dc.Wasm.decode.global(2n+f, rest1) ==
         Some{Dc.Wasm.Decoded{Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, VBP.i64()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w1}}]}, g23}}
           : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Global>>} =
    (%Equal.sym(List<&2, Word(8n)>,
       List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.sleb64(w1), [Em.Emit.b(11)]), g23),
       List.append(&2, Word(8n), Em.Emit.sleb64(w1), Con{Em.Emit.b(11), g23}), eg1_assoc) :
       {Dc.Wasm.decode.global(2n+f, Con{Em.Emit.b(126), Con{Em.Emit.b(1), Con{Em.Emit.b(66), _}}}) ==
        Some{Dc.Wasm.Decoded{Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, VBP.i64()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w1}}]}, g23}}
          : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Global>>};
     EMP.EMP.global_i64_round(f, w1, g23))
  +g0_val: Sx.Wasm.Global = Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, VBP.i64()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Em.Emit.u32_to_w64(65536)}}]}
  +g1_val: Sx.Wasm.Global = Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, VBP.i64()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w1}}]}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Global>>,
    Dc.Wasm.decode.global(2n+f, rest1),
    Some{Dc.Wasm.Decoded{g1_val, g23}}, eg1) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Global>,
      Dc.Wasm.decode.cons(Sx.Wasm.Global, g0_val,
        Dc.Wasm.decode.bind(Sx.Wasm.Global, List<&2, Sx.Wasm.Global>, _,
          x => r => Dc.Wasm.decode.cons(Sx.Wasm.Global, x,
            Dc.Wasm.decode.items(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, 2n+f, 2n, r))))) ==
     Some{VBP.linked_globals(min_pages)} : Maybe<&2, List<&2, Sx.Wasm.Global>>}
  {==}

def VBP.linked_exports() -> List<&2, Sx.Wasm.Export>:
  [
    Sx.Wasm.Export{Em.Emit.name.memory(), Sx.Wasm.Externidx.memory{0}},
    Sx.Wasm.Export{Em.Emit.name.alloc(), Sx.Wasm.Externidx.func{0}},
    Sx.Wasm.Export{Em.Emit.name.run(), Sx.Wasm.Externidx.func{1}}
  ]

def VBP.export_section_body() -> List<&2, Word(8n)>:
  +e0 = Em.Emit.cat(Em.Emit.sized(Em.Emit.name.memory()), [Em.Emit.b(2), Em.Emit.b(0)])
  +e1 = Em.Emit.cat(Em.Emit.sized(Em.Emit.name.alloc()), [Em.Emit.b(0), Em.Emit.b(0)])
  +e2 = Em.Emit.cat(Em.Emit.sized(Em.Emit.name.run()), [Em.Emit.b(0), Em.Emit.b(1)])
  Em.Emit.vec(3, Em.Emit.cat(e0, Em.Emit.cat(e1, e2)))

def VBP.decode_export_section_part() ->
  {Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}) ==
   Some{VBP.linked_exports()} : Maybe<&2, List<&2, Sx.Wasm.Export>>}:
  {==}

def VBP.closure_elem(fns: List<&2, U32>) -> Sx.Wasm.Elem:
  Sx.Wasm.Elem{
    True{},
    Sx.Wasm.Heaptype.idx{4},
    ETP.ETP.spec_ref_exprs(fns),
    Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}
  }

def VBP.elem_section_body(+fns: List<&2, U32>) -> List<&2, Word(8n)>:
  +seg = Em.Emit.cat(
    [Em.Emit.b(6), Em.Emit.b(0), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(99), Em.Emit.b(4)],
    Em.Emit.vec(Em.Emit.len(U32, fns), ET.EmitTable.ref_func_exprs(fns)))
  Em.Emit.vec(1, seg)

def VBP.decode_elem_section_part(
  +h: U32, +t: List<&2, U32>,
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), VBP.elem_section_body(Con{h, t})))) ==
          List.length(&2, Word(8n), VBP.elem_section_body(Con{h, t})) : Nat}
) -> {Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{VBP.elem_section_body(Con{h, t})}) ==
      Some{[VBP.closure_elem(Con{h, t})]} : Maybe<&2, List<&2, Sx.Wasm.Elem>>}:
  +fns = {Con{h, t} : List<&2, U32>}
  +rf = ET.EmitTable.ref_func_exprs(fns)
  +u = Em.Emit.len(U32, fns)
  +n = List.length(&2, U32, fns)
  +v = Em.Emit.vec(u, rf)
  +body = VBP.elem_section_body(fns)
  +hle_rf = VBP.len_ref_exprs_ge(fns)
  +hle_v = VBP.nat_le_trans(n, List.length(&2, Word(8n), rf), List.length(&2, Word(8n), v),
    hle_rf, VBP.len_app_le_r(Word(8n), Em.Emit.uleb(u), rf))
  +hle_body = VBP.nat_le_trans(n, List.length(&2, Word(8n), v), List.length(&2, Word(8n), body),
    hle_v, VBP.len_app_le_r(Word(8n),
      [Em.Emit.b(1), Em.Emit.b(6), Em.Emit.b(0), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(99), Em.Emit.b(4)], v))
  +hlen = VBP.u32_fit_to_emit_len(U32, fns, VBP.u32_fit_le(n, List.length(&2, Word(8n), body), hle_body, hfit))
  +hhas0 = WEP.WEP.has_of_nat(n, u, rf, hlen, hle_rf)
  +hhas: {Dc.Wasm.has(List.append(&2, Word(8n), rf, Nil{}), u) == True{} : Bool} =
    (%Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), rf, Nil{}), rf, WEP.WEP.app_nil(Word(8n), rf)) :
       {Dc.Wasm.has(_, u) == True{} : Bool}; hhas0)
  +f: Nat = 7n+List.length(&2, Word(8n), v)
  +seg = Em.Emit.cat([Em.Emit.b(6), Em.Emit.b(0), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(99), Em.Emit.b(4)], v)
  +ee: {Dc.Wasm.decode.elem(2n+f, seg) == Some{Dc.Wasm.Decoded{VBP.closure_elem(fns), Nil{}}}
        : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Elem>>} =
    (%WEP.WEP.app_nil(Word(8n), seg) :
       {Dc.Wasm.decode.elem(2n+f, _) == Some{Dc.Wasm.Decoded{VBP.closure_elem(fns), Nil{}}}
         : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Elem>>};
     ETP.ETP.elem_entry_round(f, fns, Nil{}, hlen, hhas))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Elem>>,
    Dc.Wasm.decode.elem(2n+f, seg),
    Some{Dc.Wasm.Decoded{VBP.closure_elem(fns), Nil{}}}, ee) :
    {Dc.Wasm.decode.done(List<&2, Sx.Wasm.Elem>,
      Dc.Wasm.decode.bind(Sx.Wasm.Elem, List<&2, Sx.Wasm.Elem>, _,
        x => r => Dc.Wasm.decode.cons(Sx.Wasm.Elem, x, Some{Dc.Wasm.Decoded{Nil{}, r}}))) ==
     Some{[VBP.closure_elem(fns)]} : Maybe<&2, List<&2, Sx.Wasm.Elem>>}
  {==}

# --- Code Section Decode (8 runtime bodies via RP.decode_* + arbitrary Bir.Func list) ---

def VBP.emit_funcs(fs: List<&2, Ir.Bir.Func>) -> List<&2, List<&2, Word(8n)>>:
  match fs:
    case Nil{}:
      []
    case Con{f, rest}:
      Con{Em.Emit.func_body(f), VBP.emit_funcs(rest)}

def VBP.spec_user_codes(fs: List<&2, Ir.Bir.Func>) -> List<&2, Dc.Wasm.Code>:
  match fs:
    case Nil{}:
      []
    case Con{Ir.Bir.Func{_, locals, body, _}, rest}:
      Con{WEP.WEP.spec_func_code(locals, body), VBP.spec_user_codes(rest)}

def VBP.funcs_stmt_ok(fs: List<&2, Ir.Bir.Func>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Ir.Bir.Func{_, _, body, _}, rest}:
      WEP.WEP.stmt_ok(body) && VBP.funcs_stmt_ok(rest)

def VBP.rt_codes(entry_fn: U32) -> List<&2, Dc.Wasm.Code>:
  [
    RP.RP.code.host_alloc(),
    RP.RP.code.host_run(entry_fn),
    RP.RP.code.rt_alloc(),
    RP.RP.code.rt_inc(),
    RP.RP.code.rt_dec(),
    RP.RP.code.rt_reuse_fb(),
    RP.RP.code.rt_v128_eq(),
    RP.RP.code.rt_hash64()
  ]

def VBP.len_emit_funcs(fs: List<&2, Ir.Bir.Func>) ->
  {List.length(&2, List<&2, Word(8n)>, VBP.emit_funcs(fs)) == List.length(&2, Ir.Bir.Func, fs) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, List<&2, Word(8n)>, VBP.emit_funcs(rest)), List.length(&2, Ir.Bir.Func, rest),
        VBP.len_emit_funcs(rest))

def VBP.len_func_body_ge_stmt(params: Nat, +locals: Nat, +body: Ir.Bir.Stmt, origin: U32) ->
  {Nat.is_le(2n+List.length(&2, Word(8n), Em.Emit.stmt(body)),
             List.length(&2, Word(8n), Em.Emit.func_body(Ir.Bir.Func{params, locals, body, origin}))) == True{} : Bool}:
  +sb = Em.Emit.stmt(body)
  +ls = Em.Emit.locals_i64(locals)
  +tail = {[Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
  +st = Em.Emit.cat(sb, tail)
  +inner = Em.Emit.cat(ls, st)
  +fb = Em.Emit.sized(inner)
  +h1: {Nat.is_le(2n+List.length(&2, Word(8n), sb), List.length(&2, Word(8n), st)) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), st), Nat.add(List.length(&2, Word(8n), sb), 3n), WEP.WEP.len_app(Word(8n), sb, tail)) :
       {Nat.is_le(2n+List.length(&2, Word(8n), sb), _) == True{} : Bool};
     %Equal.sym(Nat, Nat.add(List.length(&2, Word(8n), sb), 3n), 3n+List.length(&2, Word(8n), sb),
       WEP.WEP.nat_add_comm(List.length(&2, Word(8n), sb), 3n)) :
       {Nat.is_le(2n+List.length(&2, Word(8n), sb), _) == True{} : Bool};
     VBP.nat_le_succ(List.length(&2, Word(8n), sb)))
  VBP.nat_le_trans(2n+List.length(&2, Word(8n), sb), List.length(&2, Word(8n), st), List.length(&2, Word(8n), fb),
    h1,
    VBP.nat_le_trans(List.length(&2, Word(8n), st), List.length(&2, Word(8n), inner), List.length(&2, Word(8n), fb),
      VBP.len_app_le_r(Word(8n), ls, st),
      VBP.len_app_le_r(Word(8n), Em.Emit.uleb(Em.Emit.len(Word(8n), inner)), inner)))

def VBP.len_user_funcs_ge(fs: List<&2, Ir.Bir.Func>) ->
  {Nat.is_le(List.length(&2, Ir.Bir.Func, fs), List.length(&2, Word(8n), Em.Emit.concat(VBP.emit_funcs(fs)))) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{Ir.Bir.Func{+p, +l, +b, +o}, +rest}:
      +fb = Em.Emit.func_body(Ir.Bir.Func{p, l, b, o})
      +rb = Em.Emit.concat(VBP.emit_funcs(rest))
      +h1 = VBP.nat_le_trans(1n, 2n+List.length(&2, Word(8n), Em.Emit.stmt(b)), List.length(&2, Word(8n), fb),
        VBP.nat_le_zero(1n+List.length(&2, Word(8n), Em.Emit.stmt(b))),
        VBP.len_func_body_ge_stmt(p, l, b, o))
      %Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), fb, rb)),
        Nat.add(List.length(&2, Word(8n), fb), List.length(&2, Word(8n), rb)), WEP.WEP.len_app(Word(8n), fb, rb)) :
        {Nat.is_le(1n+List.length(&2, Ir.Bir.Func, rest), _) == True{} : Bool}
      WEP.WEP.nat_le_add_both(1n, List.length(&2, Word(8n), fb),
        List.length(&2, Ir.Bir.Func, rest), List.length(&2, Word(8n), rb),
        h1, VBP.len_user_funcs_ge(rest))

def VBP.decode_user_codes(
  fs: List<&2, Ir.Bir.Func>, +fu: Nat,
  +hok: {VBP.funcs_stmt_ok(fs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), Em.Emit.concat(VBP.emit_funcs(fs))))) ==
          List.length(&2, Word(8n), Em.Emit.concat(VBP.emit_funcs(fs))) : Nat},
  +hfu: {Nat.is_le(List.length(&2, Word(8n), Em.Emit.concat(VBP.emit_funcs(fs))), fu) == True{} : Bool}
) -> {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, List.length(&2, Ir.Bir.Func, fs),
        Em.Emit.concat(VBP.emit_funcs(fs))) ==
      Some{Dc.Wasm.Decoded{VBP.spec_user_codes(fs), Nil{}}}
        : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}:
  match fs:
    case Nil{}:
      {==}
    case Con{Ir.Bir.Func{+p, +l, +b, +o}, +rest}:
      +fb = Em.Emit.func_body(Ir.Bir.Func{p, l, b, o})
      +rb = Em.Emit.concat(VBP.emit_funcs(rest))
      +all = List.append(&2, Word(8n), fb, rb)
      +inner = WEP.WEP.func_inner_bytes(l, b)
      +hok_hd = VBP.and_l(WEP.WEP.stmt_ok(b), VBP.funcs_stmt_ok(rest), hok)
      +hok_tl = VBP.and_r(WEP.WEP.stmt_ok(b), VBP.funcs_stmt_ok(rest), hok)
      +hle_fb = VBP.len_app_le_l(Word(8n), fb, rb)
      +hle_rb = VBP.len_app_le_r(Word(8n), fb, rb)
      +hle_in = VBP.nat_le_trans(List.length(&2, Word(8n), inner), List.length(&2, Word(8n), fb), List.length(&2, Word(8n), all),
        VBP.len_app_le_r(Word(8n), Em.Emit.uleb(Em.Emit.len(Word(8n), inner)), inner), hle_fb)
      +hfit_in = VBP.u32_fit_to_emit_len(Word(8n), inner, VBP.u32_fit_le(List.length(&2, Word(8n), inner), List.length(&2, Word(8n), all), hle_in, hfit))
      +hfit_rb = VBP.u32_fit_le(List.length(&2, Word(8n), rb), List.length(&2, Word(8n), all), hle_rb, hfit)
      +hfu_rb = VBP.nat_le_trans(List.length(&2, Word(8n), rb), List.length(&2, Word(8n), all), fu, hle_rb, hfu)
      +hfu_hd = VBP.nat_le_trans(2n+List.length(&2, Word(8n), Em.Emit.stmt(b)), List.length(&2, Word(8n), fb), fu,
        VBP.len_func_body_ge_stmt(p, l, b, o),
        VBP.nat_le_trans(List.length(&2, Word(8n), fb), List.length(&2, Word(8n), all), fu, hle_fb, hfu))
      +ehd = VBP.decode_code_ge(2n+List.length(&2, Word(8n), Em.Emit.stmt(b)), fu, all,
        Dc.Wasm.Decoded{WEP.WEP.spec_func_code(l, b), rb}, hfu_hd,
        WEP.WEP.func_body_round(p, l, b, o, rb, hok_hd, hfit_in))
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
        Dc.Wasm.decode.code(fu, all),
        Some{Dc.Wasm.Decoded{WEP.WEP.spec_func_code(l, b), rb}}, ehd) :
        {Dc.Wasm.decode.bind(Dc.Wasm.Code, List<&2, Dc.Wasm.Code>, _,
           x => r => Dc.Wasm.decode.cons(Dc.Wasm.Code, x,
             Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, List.length(&2, Ir.Bir.Func, rest), r))) ==
         Some{Dc.Wasm.Decoded{Con{WEP.WEP.spec_func_code(l, b), VBP.spec_user_codes(rest)}, Nil{}}}
           : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>,
        Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, List.length(&2, Ir.Bir.Func, rest), rb),
        Some{Dc.Wasm.Decoded{VBP.spec_user_codes(rest), Nil{}}},
        VBP.decode_user_codes(rest, fu, hok_tl, hfit_rb, hfu_rb)) :
        {Dc.Wasm.decode.cons(Dc.Wasm.Code, WEP.WEP.spec_func_code(l, b), _) ==
         Some{Dc.Wasm.Decoded{Con{WEP.WEP.spec_func_code(l, b), VBP.spec_user_codes(rest)}, Nil{}}}
           : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
      {==}

def VBP.rt_alloc_len_ge71() ->
  {Nat.is_le(71n, List.length(&2, Word(8n), Rt.Rt.body.rt_alloc())) == True{} : Bool}:
  {==}

def VBP.len_rt_concat_ge71(+entry_fn: U32, +tail: List<&2, Word(8n)>) ->
  {Nat.is_le(71n, List.length(&2, Word(8n),
     List.append(&2, Word(8n), Rt.Rt.body.host_alloc(),
     List.append(&2, Word(8n), Rt.Rt.body.host_run(entry_fn),
     List.append(&2, Word(8n), Rt.Rt.body.rt_alloc(), tail))))) == True{} : Bool}:
  +s2 = List.append(&2, Word(8n), Rt.Rt.body.rt_alloc(), tail)
  +s1 = List.append(&2, Word(8n), Rt.Rt.body.host_run(entry_fn), s2)
  +s0 = List.append(&2, Word(8n), Rt.Rt.body.host_alloc(), s1)
  VBP.nat_le_trans(71n, List.length(&2, Word(8n), Rt.Rt.body.rt_alloc()), List.length(&2, Word(8n), s0),
    VBP.rt_alloc_len_ge71(),
    VBP.nat_le_trans(List.length(&2, Word(8n), Rt.Rt.body.rt_alloc()), List.length(&2, Word(8n), s2), List.length(&2, Word(8n), s0),
      VBP.len_app_le_l(Word(8n), Rt.Rt.body.rt_alloc(), tail),
      VBP.nat_le_trans(List.length(&2, Word(8n), s2), List.length(&2, Word(8n), s1), List.length(&2, Word(8n), s0),
        VBP.len_app_le_r(Word(8n), Rt.Rt.body.host_run(entry_fn), s2),
        VBP.len_app_le_r(Word(8n), Rt.Rt.body.host_alloc(), s1))))

def VBP.concat_app(xs: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>) ->
  {Em.Emit.concat(List.append(&2, List<&2, Word(8n)>, xs, ys)) ==
   List.append(&2, Word(8n), Em.Emit.concat(xs), Em.Emit.concat(ys)) : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(List<&2, Word(8n)>,
        List.append(&2, Word(8n), h, Em.Emit.concat(List.append(&2, List<&2, Word(8n)>, t, ys))),
        List.append(&2, Word(8n), h, List.append(&2, Word(8n), Em.Emit.concat(t), Em.Emit.concat(ys))),
        List.append(&2, Word(8n), List.append(&2, Word(8n), h, Em.Emit.concat(t)), Em.Emit.concat(ys)),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, r => List.append(&2, Word(8n), h, r),
          Em.Emit.concat(List.append(&2, List<&2, Word(8n)>, t, ys)),
          List.append(&2, Word(8n), Em.Emit.concat(t), Em.Emit.concat(ys)),
          VBP.concat_app(t, ys)),
        Equal.sym(List<&2, Word(8n)>,
          List.append(&2, Word(8n), List.append(&2, Word(8n), h, Em.Emit.concat(t)), Em.Emit.concat(ys)),
          List.append(&2, Word(8n), h, List.append(&2, Word(8n), Em.Emit.concat(t), Em.Emit.concat(ys))),
          WEP.WEP.app_assoc(Word(8n), h, Em.Emit.concat(t), Em.Emit.concat(ys))))

def VBP.decode_code_step(
  +fu: Nat, +n: Nat, +bs: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>,
  +c: Dc.Wasm.Code, +cs: List<&2, Dc.Wasm.Code>,
  hc: {Dc.Wasm.decode.code(fu, List.append(&2, Word(8n), bs, rest)) == Some{Dc.Wasm.Decoded{c, rest}}
       : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  hcs: {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, n, rest) == Some{Dc.Wasm.Decoded{cs, Nil{}}}
        : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
) -> {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, 1n+n, List.append(&2, Word(8n), bs, rest)) ==
      Some{Dc.Wasm.Decoded{Con{c, cs}, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>,
    Dc.Wasm.decode.code(fu, List.append(&2, Word(8n), bs, rest)),
    Some{Dc.Wasm.Decoded{c, rest}}, hc) :
    {Dc.Wasm.decode.bind(Dc.Wasm.Code, List<&2, Dc.Wasm.Code>, _,
       x => r => Dc.Wasm.decode.cons(Dc.Wasm.Code, x,
         Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, n, r))) ==
     Some{Dc.Wasm.Decoded{Con{c, cs}, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>,
    Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, n, rest),
    Some{Dc.Wasm.Decoded{cs, Nil{}}}, hcs) :
    {Dc.Wasm.decode.cons(Dc.Wasm.Code, c, _) ==
     Some{Dc.Wasm.Decoded{Con{c, cs}, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
  {==}

def VBP.decode_8_and_user(
  +fu: Nat, +n: Nat, +ub: List<&2, Word(8n)>, +uc: List<&2, Dc.Wasm.Code>,
  +b0: List<&2, Word(8n)>, +b1: List<&2, Word(8n)>, +b2: List<&2, Word(8n)>, +b3: List<&2, Word(8n)>,
  +b4: List<&2, Word(8n)>, +b5: List<&2, Word(8n)>, +b6: List<&2, Word(8n)>, +b7: List<&2, Word(8n)>,
  +c0: Dc.Wasm.Code, +c1: Dc.Wasm.Code, +c2: Dc.Wasm.Code, +c3: Dc.Wasm.Code,
  +c4: Dc.Wasm.Code, +c5: Dc.Wasm.Code, +c6: Dc.Wasm.Code, +c7: Dc.Wasm.Code,
  +f0: Nat, +f1: Nat, +f2: Nat, +f3: Nat, +f4: Nat, +f5: Nat, +f6: Nat, +f7: Nat,
  hle0: {Nat.is_le(f0, fu) == True{} : Bool}, hle1: {Nat.is_le(f1, fu) == True{} : Bool},
  hle2: {Nat.is_le(f2, fu) == True{} : Bool}, hle3: {Nat.is_le(f3, fu) == True{} : Bool},
  hle4: {Nat.is_le(f4, fu) == True{} : Bool}, hle5: {Nat.is_le(f5, fu) == True{} : Bool},
  hle6: {Nat.is_le(f6, fu) == True{} : Bool}, hle7: {Nat.is_le(f7, fu) == True{} : Bool},
  h0: {Dc.Wasm.decode.code(f0, b0) == Some{Dc.Wasm.Decoded{c0, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  h1: {Dc.Wasm.decode.code(f1, b1) == Some{Dc.Wasm.Decoded{c1, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  h2: {Dc.Wasm.decode.code(f2, b2) == Some{Dc.Wasm.Decoded{c2, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  h3: {Dc.Wasm.decode.code(f3, b3) == Some{Dc.Wasm.Decoded{c3, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  h4: {Dc.Wasm.decode.code(f4, b4) == Some{Dc.Wasm.Decoded{c4, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  h5: {Dc.Wasm.decode.code(f5, b5) == Some{Dc.Wasm.Decoded{c5, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  h6: {Dc.Wasm.decode.code(f6, b6) == Some{Dc.Wasm.Decoded{c6, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  h7: {Dc.Wasm.decode.code(f7, b7) == Some{Dc.Wasm.Decoded{c7, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Code>>},
  hu: {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, n, ub) == Some{Dc.Wasm.Decoded{uc, Nil{}}}
       : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
) -> {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, 8n+n,
        List.append(&2, Word(8n), b0,
        List.append(&2, Word(8n), b1,
        List.append(&2, Word(8n), b2,
        List.append(&2, Word(8n), b3,
        List.append(&2, Word(8n), b4,
        List.append(&2, Word(8n), b5,
        List.append(&2, Word(8n), b6,
        List.append(&2, Word(8n), b7, ub))))))))) ==
      Some{Dc.Wasm.Decoded{Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, uc}}}}}}}}, Nil{}}}
        : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}:
  +r7 = List.append(&2, Word(8n), b7, ub)
  +r6 = List.append(&2, Word(8n), b6, r7)
  +r5 = List.append(&2, Word(8n), b5, r6)
  +r4 = List.append(&2, Word(8n), b4, r5)
  +r3 = List.append(&2, Word(8n), b3, r4)
  +r2 = List.append(&2, Word(8n), b2, r3)
  +r1 = List.append(&2, Word(8n), b1, r2)
  +r0 = List.append(&2, Word(8n), b0, r1)
  +s7 = VBP.decode_code_step(fu, n, b7, ub, c7, uc,
    VBP.decode_code_ge(f7, fu, r7, Dc.Wasm.Decoded{c7, ub}, hle7, VBP.decode_code_append(f7, b7, ub, c7, h7)), hu)
  +s6 = VBP.decode_code_step(fu, 1n+n, b6, r7, c6, Con{c7, uc},
    VBP.decode_code_ge(f6, fu, r6, Dc.Wasm.Decoded{c6, r7}, hle6, VBP.decode_code_append(f6, b6, r7, c6, h6)), s7)
  +s5 = VBP.decode_code_step(fu, 2n+n, b5, r6, c5, Con{c6, Con{c7, uc}},
    VBP.decode_code_ge(f5, fu, r5, Dc.Wasm.Decoded{c5, r6}, hle5, VBP.decode_code_append(f5, b5, r6, c5, h5)), s6)
  +s4 = VBP.decode_code_step(fu, 3n+n, b4, r5, c4, Con{c5, Con{c6, Con{c7, uc}}},
    VBP.decode_code_ge(f4, fu, r4, Dc.Wasm.Decoded{c4, r5}, hle4, VBP.decode_code_append(f4, b4, r5, c4, h4)), s5)
  +s3 = VBP.decode_code_step(fu, 4n+n, b3, r4, c3, Con{c4, Con{c5, Con{c6, Con{c7, uc}}}},
    VBP.decode_code_ge(f3, fu, r3, Dc.Wasm.Decoded{c3, r4}, hle3, VBP.decode_code_append(f3, b3, r4, c3, h3)), s4)
  +s2 = VBP.decode_code_step(fu, 5n+n, b2, r3, c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, uc}}}}},
    VBP.decode_code_ge(f2, fu, r2, Dc.Wasm.Decoded{c2, r3}, hle2, VBP.decode_code_append(f2, b2, r3, c2, h2)), s3)
  +s1 = VBP.decode_code_step(fu, 6n+n, b1, r2, c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, uc}}}}}},
    VBP.decode_code_ge(f1, fu, r1, Dc.Wasm.Decoded{c1, r2}, hle1, VBP.decode_code_append(f1, b1, r2, c1, h1)), s2)
  VBP.decode_code_step(fu, 7n+n, b0, r1, c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, uc}}}}}}},
    VBP.decode_code_ge(f0, fu, r0, Dc.Wasm.Decoded{c0, r1}, hle0, VBP.decode_code_append(f0, b0, r1, c0, h0)), s1)

def VBP.rt_bodies_eq(+entry_fn: U32) ->
  {Rt.Rt.bodies(entry_fn) ==
   [Rt.Rt.body.host_alloc(), Rt.Rt.body.host_run(entry_fn), Rt.Rt.body.rt_alloc(), Rt.Rt.body.rt_inc(),
    Rt.Rt.body.rt_dec(), Rt.Rt.body.rt_reuse_fb(), Rt.Rt.body.rt_v128_eq(), Rt.Rt.body.rt_hash64()]
      : List<&2, List<&2, Word(8n)>>}:
  {==}

def VBP.concat_app_8(
  +b0: List<&2, Word(8n)>, +b1: List<&2, Word(8n)>, +b2: List<&2, Word(8n)>, +b3: List<&2, Word(8n)>,
  +b4: List<&2, Word(8n)>, +b5: List<&2, Word(8n)>, +b6: List<&2, Word(8n)>, +b7: List<&2, Word(8n)>,
  +ubs: List<&2, List<&2, Word(8n)>>
) -> {Em.Emit.concat(List.append(&2, List<&2, Word(8n)>, [b0, b1, b2, b3, b4, b5, b6, b7], ubs)) ==
      List.append(&2, Word(8n), b0,
      List.append(&2, Word(8n), b1,
      List.append(&2, Word(8n), b2,
      List.append(&2, Word(8n), b3,
      List.append(&2, Word(8n), b4,
      List.append(&2, Word(8n), b5,
      List.append(&2, Word(8n), b6,
      List.append(&2, Word(8n), b7, Em.Emit.concat(ubs))))))))) : List<&2, Word(8n)>}:
  {==}

def VBP.rt_codes_app_eq(+entry_fn: U32, +uc: List<&2, Dc.Wasm.Code>) ->
  {List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), uc) ==
   Con{RP.RP.code.host_alloc(), Con{RP.RP.code.host_run(entry_fn), Con{RP.RP.code.rt_alloc(), Con{RP.RP.code.rt_inc(),
   Con{RP.RP.code.rt_dec(), Con{RP.RP.code.rt_reuse_fb(), Con{RP.RP.code.rt_v128_eq(), Con{RP.RP.code.rt_hash64(), uc}}}}}}}}
     : List<&2, Dc.Wasm.Code>}:
  {==}

def VBP.len_rt_concat_ge_dec(+entry_fn: U32) ->
  {Nat.is_le(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), Em.Emit.concat(Rt.Rt.bodies(entry_fn)))) == True{} : Bool}:
  +t5 = List.append(&2, Word(8n), Rt.Rt.body.rt_reuse_fb(),
        List.append(&2, Word(8n), Rt.Rt.body.rt_v128_eq(),
        List.append(&2, Word(8n), Rt.Rt.body.rt_hash64(), Nil{})))
  +t4 = List.append(&2, Word(8n), Rt.Rt.body.rt_dec(), t5)
  +t3 = List.append(&2, Word(8n), Rt.Rt.body.rt_inc(), t4)
  +t2 = List.append(&2, Word(8n), Rt.Rt.body.rt_alloc(), t3)
  +t1 = List.append(&2, Word(8n), Rt.Rt.body.host_run(entry_fn), t2)
  +h0 = VBP.nat_le_trans(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), Rt.Rt.body.rt_dec()), List.length(&2, Word(8n), t4),
          RP.RP.rt_dec_fuel_le_body(), VBP.len_app_le_l(Word(8n), Rt.Rt.body.rt_dec(), t5))
  +h1 = VBP.nat_le_trans(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), t4), List.length(&2, Word(8n), t3), h0, VBP.len_app_le_r(Word(8n), Rt.Rt.body.rt_inc(), t4))
  +h2 = VBP.nat_le_trans(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), t3), List.length(&2, Word(8n), t2), h1, VBP.len_app_le_r(Word(8n), Rt.Rt.body.rt_alloc(), t3))
  +h3 = VBP.nat_le_trans(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), t2), List.length(&2, Word(8n), t1), h2, VBP.len_app_le_r(Word(8n), Rt.Rt.body.host_run(entry_fn), t2))
  VBP.nat_le_trans(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), t1), List.length(&2, Word(8n), Em.Emit.concat(Rt.Rt.bodies(entry_fn))),
    h3, VBP.len_app_le_r(Word(8n), Rt.Rt.body.host_alloc(), t1))

def VBP.decode_rt_and_user_codes(
  +entry_fn: U32, +fs: List<&2, Ir.Bir.Func>, +fu: Nat,
  +hok: {VBP.funcs_stmt_ok(fs) == True{} : Bool},
  +hfit_u: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), Em.Emit.concat(VBP.emit_funcs(fs))))) ==
            List.length(&2, Word(8n), Em.Emit.concat(VBP.emit_funcs(fs))) : Nat},
  +hfu71: {Nat.is_le(71n, fu) == True{} : Bool},
  +hfudec: {Nat.is_le(RP.RP.rt_dec_fuel(), fu) == True{} : Bool},
  +hfu_u: {Nat.is_le(List.length(&2, Word(8n), Em.Emit.concat(VBP.emit_funcs(fs))), fu) == True{} : Bool}
) -> {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, 8n+List.length(&2, Ir.Bir.Func, fs),
        Em.Emit.concat(List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), VBP.emit_funcs(fs)))) ==
      Some{Dc.Wasm.Decoded{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs)), Nil{}}}
        : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}:
  %Equal.sym(List<&2, List<&2, Word(8n)>>, Rt.Rt.bodies(entry_fn),
    [Rt.Rt.body.host_alloc(), Rt.Rt.body.host_run(entry_fn), Rt.Rt.body.rt_alloc(), Rt.Rt.body.rt_inc(),
     Rt.Rt.body.rt_dec(), Rt.Rt.body.rt_reuse_fb(), Rt.Rt.body.rt_v128_eq(), Rt.Rt.body.rt_hash64()],
    VBP.rt_bodies_eq(entry_fn)) :
    {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, 8n+List.length(&2, Ir.Bir.Func, fs),
       Em.Emit.concat(List.append(&2, List<&2, Word(8n)>, _, VBP.emit_funcs(fs)))) ==
     Some{Dc.Wasm.Decoded{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs)), Nil{}}}
       : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
  %Equal.sym(List<&2, Word(8n)>,
    Em.Emit.concat(List.append(&2, List<&2, Word(8n)>,
      [Rt.Rt.body.host_alloc(), Rt.Rt.body.host_run(entry_fn), Rt.Rt.body.rt_alloc(), Rt.Rt.body.rt_inc(),
       Rt.Rt.body.rt_dec(), Rt.Rt.body.rt_reuse_fb(), Rt.Rt.body.rt_v128_eq(), Rt.Rt.body.rt_hash64()],
      VBP.emit_funcs(fs))),
    List.append(&2, Word(8n), Rt.Rt.body.host_alloc(),
    List.append(&2, Word(8n), Rt.Rt.body.host_run(entry_fn),
    List.append(&2, Word(8n), Rt.Rt.body.rt_alloc(),
    List.append(&2, Word(8n), Rt.Rt.body.rt_inc(),
    List.append(&2, Word(8n), Rt.Rt.body.rt_dec(),
    List.append(&2, Word(8n), Rt.Rt.body.rt_reuse_fb(),
    List.append(&2, Word(8n), Rt.Rt.body.rt_v128_eq(),
    List.append(&2, Word(8n), Rt.Rt.body.rt_hash64(), Em.Emit.concat(VBP.emit_funcs(fs)))))))))),
    VBP.concat_app_8(
      Rt.Rt.body.host_alloc(), Rt.Rt.body.host_run(entry_fn), Rt.Rt.body.rt_alloc(), Rt.Rt.body.rt_inc(),
      Rt.Rt.body.rt_dec(), Rt.Rt.body.rt_reuse_fb(), Rt.Rt.body.rt_v128_eq(), Rt.Rt.body.rt_hash64(),
      VBP.emit_funcs(fs))) :
    {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, 8n+List.length(&2, Ir.Bir.Func, fs), _) ==
     Some{Dc.Wasm.Decoded{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs)), Nil{}}}
       : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
  %Equal.sym(List<&2, Dc.Wasm.Code>,
    List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs)),
    Con{RP.RP.code.host_alloc(), Con{RP.RP.code.host_run(entry_fn), Con{RP.RP.code.rt_alloc(), Con{RP.RP.code.rt_inc(),
    Con{RP.RP.code.rt_dec(), Con{RP.RP.code.rt_reuse_fb(), Con{RP.RP.code.rt_v128_eq(), Con{RP.RP.code.rt_hash64(), VBP.spec_user_codes(fs)}}}}}}}},
    VBP.rt_codes_app_eq(entry_fn, VBP.spec_user_codes(fs))) :
    {Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, 8n+List.length(&2, Ir.Bir.Func, fs),
       List.append(&2, Word(8n), Rt.Rt.body.host_alloc(),
       List.append(&2, Word(8n), Rt.Rt.body.host_run(entry_fn),
       List.append(&2, Word(8n), Rt.Rt.body.rt_alloc(),
       List.append(&2, Word(8n), Rt.Rt.body.rt_inc(),
       List.append(&2, Word(8n), Rt.Rt.body.rt_dec(),
       List.append(&2, Word(8n), Rt.Rt.body.rt_reuse_fb(),
       List.append(&2, Word(8n), Rt.Rt.body.rt_v128_eq(),
       List.append(&2, Word(8n), Rt.Rt.body.rt_hash64(), Em.Emit.concat(VBP.emit_funcs(fs))))))))))) ==
     Some{Dc.Wasm.Decoded{_, Nil{}}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>}
  VBP.decode_8_and_user(fu, List.length(&2, Ir.Bir.Func, fs), Em.Emit.concat(VBP.emit_funcs(fs)), VBP.spec_user_codes(fs),
    Rt.Rt.body.host_alloc(), Rt.Rt.body.host_run(entry_fn), Rt.Rt.body.rt_alloc(), Rt.Rt.body.rt_inc(),
    Rt.Rt.body.rt_dec(), Rt.Rt.body.rt_reuse_fb(), Rt.Rt.body.rt_v128_eq(), Rt.Rt.body.rt_hash64(),
    RP.RP.code.host_alloc(), RP.RP.code.host_run(entry_fn), RP.RP.code.rt_alloc(), RP.RP.code.rt_inc(),
    RP.RP.code.rt_dec(), RP.RP.code.rt_reuse_fb(), RP.RP.code.rt_v128_eq(), RP.RP.code.rt_hash64(),
    Nat.add(20n, 0n), Nat.add(10n, 0n), Nat.add(71n, 0n), Nat.add(28n, 0n),
    RP.RP.rt_dec_fuel(), Nat.add(27n, 0n), Nat.add(64n, 0n), Nat.add(55n, 0n),
    VBP.nat_le_trans(Nat.add(20n, 0n), 71n, fu, {==}, hfu71),
    VBP.nat_le_trans(Nat.add(10n, 0n), 71n, fu, {==}, hfu71),
    VBP.nat_le_trans(Nat.add(71n, 0n), 71n, fu, {==}, hfu71),
    VBP.nat_le_trans(Nat.add(28n, 0n), 71n, fu, {==}, hfu71),
    hfudec,
    VBP.nat_le_trans(Nat.add(27n, 0n), 71n, fu, {==}, hfu71),
    VBP.nat_le_trans(Nat.add(64n, 0n), 71n, fu, {==}, hfu71),
    VBP.nat_le_trans(Nat.add(55n, 0n), 71n, fu, {==}, hfu71),
    RP.RP.decode_host_alloc(0n), RP.RP.decode_host_run(0n, entry_fn), RP.RP.decode_rt_alloc(0n), RP.RP.decode_rt_inc(0n),
    RP.RP.decode_rt_dec_exact(), RP.RP.decode_rt_reuse_fb(0n), RP.RP.decode_rt_v128_eq(0n), RP.RP.decode_rt_hash64(0n),
    VBP.decode_user_codes(fs, fu, hok, hfit_u, hfu_u))

def VBP.code_section_body(+entry_fn: U32, +fs: List<&2, Ir.Bir.Func>) -> List<&2, Word(8n)>:
  +all_bodies = List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), VBP.emit_funcs(fs))
  Em.Emit.vec(Em.Emit.len(List<&2, Word(8n)>, all_bodies), Em.Emit.concat(all_bodies))

def VBP.decode_code_section_part(
  +entry_fn: U32, +fs: List<&2, Ir.Bir.Func>,
  +hok: {VBP.funcs_stmt_ok(fs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), VBP.code_section_body(entry_fn, fs)))) ==
          List.length(&2, Word(8n), VBP.code_section_body(entry_fn, fs)) : Nat}
) -> {Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, fs)}) ==
      Some{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs))}
        : Maybe<&2, List<&2, Dc.Wasm.Code>>}:
  +all_bodies = List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), VBP.emit_funcs(fs))
  +items = Em.Emit.concat(all_bodies)
  +u = Em.Emit.len(List<&2, Word(8n)>, all_bodies)
  +body = VBP.code_section_body(entry_fn, fs)
  +fu: Nat = 1n+List.length(&2, Word(8n), body)
  +n = List.length(&2, Ir.Bir.Func, fs)
  +ub = Em.Emit.concat(VBP.emit_funcs(fs))
  +rtb = Em.Emit.concat(Rt.Rt.bodies(entry_fn))
  +elen_all = Equal.cong(Nat, Nat, x => 8n+x,
    List.length(&2, List<&2, Word(8n)>, VBP.emit_funcs(fs)), n, VBP.len_emit_funcs(fs))
  +ecat = VBP.concat_app(Rt.Rt.bodies(entry_fn), VBP.emit_funcs(fs))
  +h71_rt: {Nat.is_le(71n, List.length(&2, Word(8n), rtb)) == True{} : Bool} =
    VBP.len_rt_concat_ge71(entry_fn,
      List.append(&2, Word(8n), Rt.Rt.body.rt_inc(),
      List.append(&2, Word(8n), Rt.Rt.body.rt_dec(),
      List.append(&2, Word(8n), Rt.Rt.body.rt_reuse_fb(),
      List.append(&2, Word(8n), Rt.Rt.body.rt_v128_eq(),
      List.append(&2, Word(8n), Rt.Rt.body.rt_hash64(), Nil{}))))))
  +hle_items_cat: {Nat.is_le(8n+n, List.length(&2, Word(8n), List.append(&2, Word(8n), rtb, ub))) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, Word(8n), List.append(&2, Word(8n), rtb, ub)),
       Nat.add(List.length(&2, Word(8n), rtb), List.length(&2, Word(8n), ub)), WEP.WEP.len_app(Word(8n), rtb, ub)) :
       {Nat.is_le(8n+n, _) == True{} : Bool};
     WEP.WEP.nat_le_add_both(8n, List.length(&2, Word(8n), rtb), n, List.length(&2, Word(8n), ub),
       VBP.nat_le_trans(8n, 71n, List.length(&2, Word(8n), rtb), {==}, h71_rt), VBP.len_user_funcs_ge(fs)))
  +hle_items: {Nat.is_le(8n+n, List.length(&2, Word(8n), items)) == True{} : Bool} =
    (%Equal.sym(List<&2, Word(8n)>, items, List.append(&2, Word(8n), rtb, ub), ecat) :
       {Nat.is_le(8n+n, List.length(&2, Word(8n), _)) == True{} : Bool}; hle_items_cat)
  +hle_ib = VBP.len_app_le_r(Word(8n), Em.Emit.uleb(u), items)
  +hfit_8n_u = VBP.u32_fit_to_emit_len(List<&2, Word(8n)>, all_bodies,
    VBP.u32_fit_le(List.length(&2, List<&2, Word(8n)>, all_bodies), List.length(&2, Word(8n), body),
      (%Equal.sym(Nat, List.length(&2, List<&2, Word(8n)>, all_bodies), 8n+n, elen_all) :
         {Nat.is_le(_, List.length(&2, Word(8n), body)) == True{} : Bool};
       VBP.nat_le_trans(8n+n, List.length(&2, Word(8n), items), List.length(&2, Word(8n), body), hle_items, hle_ib)),
      hfit))
  +hfit_8n = Equal.trans(Nat, U32.to_nat(u), List.length(&2, List<&2, Word(8n)>, all_bodies), 8n+n, hfit_8n_u, elen_all)
  +hle_ub_items: {Nat.is_le(List.length(&2, Word(8n), ub), List.length(&2, Word(8n), items)) == True{} : Bool} =
    (%Equal.sym(List<&2, Word(8n)>, items, List.append(&2, Word(8n), rtb, ub), ecat) :
       {Nat.is_le(List.length(&2, Word(8n), ub), List.length(&2, Word(8n), _)) == True{} : Bool};
     VBP.len_app_le_r(Word(8n), rtb, ub))
  +hle_ub_body = VBP.nat_le_trans(List.length(&2, Word(8n), ub), List.length(&2, Word(8n), items), List.length(&2, Word(8n), body), hle_ub_items, hle_ib)
  +hfit_u = VBP.u32_fit_le(List.length(&2, Word(8n), ub), List.length(&2, Word(8n), body), hle_ub_body, hfit)
  +hfu_u = VBP.nat_le_trans(List.length(&2, Word(8n), ub), List.length(&2, Word(8n), body), fu, hle_ub_body, VBP.nat_le_succ(List.length(&2, Word(8n), body)))
  +h71_items: {Nat.is_le(71n, List.length(&2, Word(8n), items)) == True{} : Bool} =
    (%Equal.sym(List<&2, Word(8n)>, items, List.append(&2, Word(8n), rtb, ub), ecat) :
       {Nat.is_le(71n, List.length(&2, Word(8n), _)) == True{} : Bool};
     VBP.nat_le_trans(71n, List.length(&2, Word(8n), rtb), List.length(&2, Word(8n), List.append(&2, Word(8n), rtb, ub)),
       h71_rt, VBP.len_app_le_l(Word(8n), rtb, ub)))
  +hfu71 = VBP.nat_le_trans(71n, List.length(&2, Word(8n), items), fu, h71_items,
    VBP.nat_le_trans(List.length(&2, Word(8n), items), List.length(&2, Word(8n), body), fu, hle_ib, VBP.nat_le_succ(List.length(&2, Word(8n), body))))
  +hdec_items: {Nat.is_le(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), items)) == True{} : Bool} =
    (%Equal.sym(List<&2, Word(8n)>, items, List.append(&2, Word(8n), rtb, ub), ecat) :
       {Nat.is_le(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), _)) == True{} : Bool};
     VBP.nat_le_trans(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), rtb), List.length(&2, Word(8n), List.append(&2, Word(8n), rtb, ub)),
       VBP.len_rt_concat_ge_dec(entry_fn), VBP.len_app_le_l(Word(8n), rtb, ub)))
  +hfudec = VBP.nat_le_trans(RP.RP.rt_dec_fuel(), List.length(&2, Word(8n), items), fu, hdec_items,
    VBP.nat_le_trans(List.length(&2, Word(8n), items), List.length(&2, Word(8n), body), fu, hle_ib, VBP.nat_le_succ(List.length(&2, Word(8n), body))))
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(u), items)),
    Some{Dc.Wasm.Decoded{u, items}}, WEP.WEP.uleb_round(u, items)) :
    {Dc.Wasm.decode.done(List<&2, Dc.Wasm.Code>,
      Dc.Wasm.decode.bind(Nat, List<&2, Dc.Wasm.Code>,
        Dc.Wasm.decode.bind(U32, Nat, _, +c2 => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, c2), c2, r)),
        k => r => Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, k, r))) ==
     Some{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs))}
       : Maybe<&2, List<&2, Dc.Wasm.Code>>}
  %Equal.sym(Bool, Dc.Wasm.has(items, u), True{}, WEP.WEP.has_of_nat(8n+n, u, items, hfit_8n, hle_items)) :
    {Dc.Wasm.decode.done(List<&2, Dc.Wasm.Code>,
      Dc.Wasm.decode.bind(Nat, List<&2, Dc.Wasm.Code>, Dc.Wasm.decode.count.if(_, u, items),
        k => r => Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, k, r))) ==
     Some{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs))}
       : Maybe<&2, List<&2, Dc.Wasm.Code>>}
  %Equal.sym(Nat, U32.to_nat(u), 8n+n, hfit_8n) :
    {Dc.Wasm.decode.done(List<&2, Dc.Wasm.Code>,
      Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, _, items)) ==
     Some{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs))}
       : Maybe<&2, List<&2, Dc.Wasm.Code>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Dc.Wasm.Code>>>,
    Dc.Wasm.decode.items(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, fu, 8n+n, items),
    Some{Dc.Wasm.Decoded{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs)), Nil{}}},
    VBP.decode_rt_and_user_codes(entry_fn, fs, fu, hok, hfit_u, hfu71, hfudec, hfu_u)) :
    {Dc.Wasm.decode.done(List<&2, Dc.Wasm.Code>, _) ==
     Some{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs))}
       : Maybe<&2, List<&2, Dc.Wasm.Code>>}
  {==}

# --- Wasm.funcs.of & Wasm.funcs.has_data for Linked Modules ---

def VBP.rt_funcs(entry_fn: U32) -> List<&2, Sx.Wasm.Func>:
  [
    RP.RP.func_of(0, RP.RP.code.host_alloc()),
    RP.RP.func_of(1, RP.RP.code.host_run(entry_fn)),
    RP.RP.func_of(3, RP.RP.code.rt_alloc()),
    RP.RP.func_of(3, RP.RP.code.rt_inc()),
    RP.RP.func_of(3, RP.RP.code.rt_dec()),
    RP.RP.func_of(4, RP.RP.code.rt_reuse_fb()),
    RP.RP.func_of(5, RP.RP.code.rt_v128_eq()),
    RP.RP.func_of(4, RP.RP.code.rt_hash64())
  ]

def VBP.user_funcs_of(ts: List<&2, U32>, fs: List<&2, Ir.Bir.Func>) -> List<&2, Sx.Wasm.Func>:
  match ts fs:
    case Con{ty, tr} Con{Ir.Bir.Func{_, locals, body, _}, fr}:
      Con{RP.RP.func_of(ty, WEP.WEP.spec_func_code(locals, body)), VBP.user_funcs_of(tr, fr)}
    case _ _:
      []

def VBP.funcs_of_user(
  ts: List<&2, U32>, fs: List<&2, Ir.Bir.Func>,
  hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool}
) -> {Dc.Wasm.funcs.of(ts, VBP.spec_user_codes(fs)) == Some{VBP.user_funcs_of(ts, fs)}
        : Maybe<&2, List<&2, Sx.Wasm.Func>>}:
  match ts fs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{Ir.Bir.Func{_, _, _, _}, _}:
      VBP.ft({None{} == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Func>>}, hlen)
    case Con{_, _} Nil{}:
      VBP.ft({None{} == Some{Nil{}} : Maybe<&2, List<&2, Sx.Wasm.Func>>}, hlen)
    case Con{+ty, +tr} Con{Ir.Bir.Func{_, +locals, +body, _}, +fr}:
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Func>>,
        Dc.Wasm.funcs.of(tr, VBP.spec_user_codes(fr)),
        Some{VBP.user_funcs_of(tr, fr)},
        VBP.funcs_of_user(tr, fr, hlen)) :
        {Dc.Wasm.funcs.cons(RP.RP.func_of(ty, WEP.WEP.spec_func_code(locals, body)), _) ==
         Some{Con{RP.RP.func_of(ty, WEP.WEP.spec_func_code(locals, body)), VBP.user_funcs_of(tr, fr)}}
           : Maybe<&2, List<&2, Sx.Wasm.Func>>}
      {==}

def VBP.funcs_of_linked(
  +entry_fn: U32, +ts: List<&2, U32>, +fs: List<&2, Ir.Bir.Func>,
  hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool}
) -> {Dc.Wasm.funcs.of(
        List.append(&2, U32, Rt.Rt.type_indices(), ts),
        List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(fs))) ==
      Some{List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(ts, fs))}
        : Maybe<&2, List<&2, Sx.Wasm.Func>>}:
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Func>>,
    Dc.Wasm.funcs.of(ts, VBP.spec_user_codes(fs)),
    Some{VBP.user_funcs_of(ts, fs)},
    VBP.funcs_of_user(ts, fs, hlen)) :
    {Dc.Wasm.funcs.cons(RP.RP.func_of(0, RP.RP.code.host_alloc()),
     Dc.Wasm.funcs.cons(RP.RP.func_of(1, RP.RP.code.host_run(entry_fn)),
     Dc.Wasm.funcs.cons(RP.RP.func_of(3, RP.RP.code.rt_alloc()),
     Dc.Wasm.funcs.cons(RP.RP.func_of(3, RP.RP.code.rt_inc()),
     Dc.Wasm.funcs.cons(RP.RP.func_of(3, RP.RP.code.rt_dec()),
     Dc.Wasm.funcs.cons(RP.RP.func_of(4, RP.RP.code.rt_reuse_fb()),
     Dc.Wasm.funcs.cons(RP.RP.func_of(5, RP.RP.code.rt_v128_eq()),
     Dc.Wasm.funcs.cons(RP.RP.func_of(4, RP.RP.code.rt_hash64()), _)))))))) ==
     Some{List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(ts, fs))}
       : Maybe<&2, List<&2, Sx.Wasm.Func>>}
  {==}

def VBP.bool_or_false_l(a: Bool, b: Bool, ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) ->
  {Bool.or(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ha) : {Bool.or(_, b) == False{} : Bool}
  hb

def VBP.or_false_l(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      VBP.ft({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def VBP.or_false_r(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      VBP.ft({b == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def VBP.instrs_has_data_app(
  xs: List<&2, Sx.Wasm.Instr>, +ys: List<&2, Sx.Wasm.Instr>,
  +hx: {Dc.Wasm.instrs.has_data(xs) == False{} : Bool},
  hy: {Dc.Wasm.instrs.has_data(ys) == False{} : Bool}
) -> {Dc.Wasm.instrs.has_data(List.append(&2, Sx.Wasm.Instr, xs, ys)) == False{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{i, +rest}:
      match i:
        case Sx.Wasm.Instr.memory_init{_, _}:
          VBP.ft({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hx))
        case Sx.Wasm.Instr.data_drop{_}:
          VBP.ft({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hx))
        case Sx.Wasm.Instr.block{_, +body}:
          VBP.bool_or_false_l(Dc.Wasm.instrs.has_data(body),
            Dc.Wasm.instrs.has_data(List.append(&2, Sx.Wasm.Instr, rest, ys)),
            VBP.or_false_l(Dc.Wasm.instrs.has_data(body), Dc.Wasm.instrs.has_data(rest), hx),
            VBP.instrs_has_data_app(rest, ys,
              VBP.or_false_r(Dc.Wasm.instrs.has_data(body), Dc.Wasm.instrs.has_data(rest), hx), hy))
        case Sx.Wasm.Instr.loop{_, +body}:
          VBP.bool_or_false_l(Dc.Wasm.instrs.has_data(body),
            Dc.Wasm.instrs.has_data(List.append(&2, Sx.Wasm.Instr, rest, ys)),
            VBP.or_false_l(Dc.Wasm.instrs.has_data(body), Dc.Wasm.instrs.has_data(rest), hx),
            VBP.instrs_has_data_app(rest, ys,
              VBP.or_false_r(Dc.Wasm.instrs.has_data(body), Dc.Wasm.instrs.has_data(rest), hx), hy))
        case Sx.Wasm.Instr.if{_, +th, +el}:
          +hth_el = VBP.or_false_l(Bool.or(Dc.Wasm.instrs.has_data(th), Dc.Wasm.instrs.has_data(el)), Dc.Wasm.instrs.has_data(rest), hx)
          +hrest = VBP.or_false_r(Bool.or(Dc.Wasm.instrs.has_data(th), Dc.Wasm.instrs.has_data(el)), Dc.Wasm.instrs.has_data(rest), hx)
          VBP.bool_or_false_l(Bool.or(Dc.Wasm.instrs.has_data(th), Dc.Wasm.instrs.has_data(el)),
            Dc.Wasm.instrs.has_data(List.append(&2, Sx.Wasm.Instr, rest, ys)),
            hth_el, VBP.instrs_has_data_app(rest, ys, hrest, hy))
        case Sx.Wasm.Instr.try_table{_, _, +body}:
          VBP.bool_or_false_l(Dc.Wasm.instrs.has_data(body),
            Dc.Wasm.instrs.has_data(List.append(&2, Sx.Wasm.Instr, rest, ys)),
            VBP.or_false_l(Dc.Wasm.instrs.has_data(body), Dc.Wasm.instrs.has_data(rest), hx),
            VBP.instrs_has_data_app(rest, ys,
              VBP.or_false_r(Dc.Wasm.instrs.has_data(body), Dc.Wasm.instrs.has_data(rest), hx), hy))
        case Sx.Wasm.Instr.const{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.eqz{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.unop{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.binop{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.relop{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.cvtop{_, _, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.vec{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.ref_null{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.ref_is_null{}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.ref_func{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.ref_as_non_null{}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.drop{}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.select{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.local_get{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.local_set{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.local_tee{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.global_get{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.global_set{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.table_get{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.table_set{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.table_size{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.table_grow{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.table_fill{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.table_copy{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.table_init{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.elem_drop{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.load{_, _, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.store{_, _, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.vload{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.vload_lane{_, _, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.vstore{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.vstore_lane{_, _, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.memory_size{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.memory_grow{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.memory_fill{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.memory_copy{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.nop{}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.unreachable{}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.br{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.br_if{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.br_table{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.br_on_null{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.br_on_non_null{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.return{}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.call{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.call_ref{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.call_indirect{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.return_call{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.return_call_ref{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.return_call_indirect{_, _}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.throw{_}: VBP.instrs_has_data_app(rest, ys, hx, hy)
        case Sx.Wasm.Instr.throw_ref{}: VBP.instrs_has_data_app(rest, ys, hx, hy)

def VBP.op_has_data_false(op: Ir.Bir.Op) ->
  {Dc.Wasm.instrs.has_data(WEP.WEP.spec_op(op)) == False{} : Bool}:
  match op:
    case Ir.Bir.Op.add{}: {==}
    case Ir.Bir.Op.sub{}: {==}
    case Ir.Bir.Op.mul{}: {==}
    case Ir.Bir.Op.and{}: {==}
    case Ir.Bir.Op.or{}: {==}
    case Ir.Bir.Op.xor{}: {==}
    case Ir.Bir.Op.shl{}: {==}
    case Ir.Bir.Op.shr_u{}: {==}
    case Ir.Bir.Op.eq{}: {==}
    case Ir.Bir.Op.ne{}: {==}
    case Ir.Bir.Op.lt_u{}: {==}
    case Ir.Bir.Op.le_u{}: {==}
    case Ir.Bir.Op.gt_u{}: {==}
    case Ir.Bir.Op.ge_u{}: {==}

def VBP.expr_has_data_false(e: Ir.Bir.Expr) ->
  {Dc.Wasm.instrs.has_data(WEP.WEP.spec_expr(e)) == False{} : Bool}:
  match e:
    case Ir.Bir.Expr.const64{_}:
      {==}
    case Ir.Bir.Expr.get{_}:
      {==}
    case Ir.Bir.Expr.op{+op, +a, +b}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(a),
        WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op)),
        VBP.expr_has_data_false(a),
        VBP.instrs_has_data_app(WEP.WEP.spec_expr(b), WEP.WEP.spec_op(op),
          VBP.expr_has_data_false(b), VBP.op_has_data_false(op)))
    case Ir.Bir.Expr.eqz{+a}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(a),
        [Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}],
        VBP.expr_has_data_false(a), {==})
    case Ir.Bir.Expr.load64{+addr, offset}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(addr),
        [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(offset)}}],
        VBP.expr_has_data_false(addr), {==})
    case Ir.Bir.Expr.load32{+addr, offset}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(addr),
        [Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}},
         Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i64{}, Some{Sx.Wasm.Pack{32n, False{}}}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(offset)}}],
        VBP.expr_has_data_false(addr), {==})
    case Ir.Bir.Expr.simd_eq{+a, +b, +len}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(a),
        WEP.WEP.ic(WEP.WEP.spec_expr(b), WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{6}])),
        VBP.expr_has_data_false(a),
        VBP.instrs_has_data_app(WEP.WEP.spec_expr(b),
          WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{6}]),
          VBP.expr_has_data_false(b),
          VBP.instrs_has_data_app(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{6}],
            VBP.expr_has_data_false(len), {==})))
    case Ir.Bir.Expr.hash64{+ptr, +len}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(ptr),
        WEP.WEP.ic(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{7}]),
        VBP.expr_has_data_false(ptr),
        VBP.instrs_has_data_app(WEP.WEP.spec_expr(len), [Sx.Wasm.Instr.call{7}],
          VBP.expr_has_data_false(len), {==}))

def VBP.exprs_has_data_false(es: List<&2, Ir.Bir.Expr>) ->
  {Dc.Wasm.instrs.has_data(WEP.WEP.spec_exprs(es)) == False{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(e), WEP.WEP.spec_exprs(rest),
        VBP.expr_has_data_false(e), VBP.exprs_has_data_false(rest))

def VBP.stmt_has_data.goal(s: Ir.Bir.Stmt, inner: Maybe<&2, List<&2, Sx.Wasm.Instr>>) -> Type:
  match inner:
    case None{}:
      {Dc.Wasm.instrs.has_data(WEP.WEP.spec_stmt.go(s, None{})) == False{} : Bool}
    case Some{+acc}:
      {Dc.Wasm.instrs.has_data(acc) == False{} : Bool} ->
      {Dc.Wasm.instrs.has_data(WEP.WEP.spec_stmt.go(s, Some{acc})) == False{} : Bool}

def VBP.stmt_has_data.go(s: Ir.Bir.Stmt, inner: Maybe<&2, List<&2, Sx.Wasm.Instr>>) ->
  VBP.stmt_has_data.goal(s, inner):
  match s inner:
    case Ir.Bir.Stmt.arm{+body, +next, +exit_depth} Some{+acc}:
      h =>
      +hblk: {Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, acc},
                WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}])}) == False{} : Bool} =
        VBP.bool_or_false_l(
          Dc.Wasm.instrs.has_data(acc),
          Dc.Wasm.instrs.has_data(WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}])),
          h,
          VBP.instrs_has_data_app(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}],
            VBP.stmt_has_data.go(body, None{}), {==}))
      VBP.stmt_has_data.go(next, Some{
        Con{Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, acc},
            WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{exit_depth}])}})(hblk)
    case Ir.Bir.Stmt.nop{} Some{+acc}: h => h
    case Ir.Bir.Stmt.seq{+a, +b} Some{+acc}: h => h
    case Ir.Bir.Stmt.set{+a, +b} Some{+acc}: h => h
    case Ir.Bir.Stmt.store64{+a, +b, +c} Some{+acc}: h => h
    case Ir.Bir.Stmt.store32{+a, +b, +c} Some{+acc}: h => h
    case Ir.Bir.Stmt.mem_copy{+a, +b, +c} Some{+acc}: h => h
    case Ir.Bir.Stmt.if{+a, +b, +c} Some{+acc}: h => h
    case Ir.Bir.Stmt.while{+a, +b} Some{+acc}: h => h
    case Ir.Bir.Stmt.switch{+a, +b, +c, +d} Some{+acc}: h => h
    case Ir.Bir.Stmt.call{+a, +b, +c} Some{+acc}: h => h
    case Ir.Bir.Stmt.call_ref{+a, +b, +c, +d} Some{+acc}: h => h
    case Ir.Bir.Stmt.ret{+a} Some{+acc}: h => h
    case Ir.Bir.Stmt.halt{+a} Some{+acc}: h => h
    case Ir.Bir.Stmt.nop{} None{}:
      {==}
    case Ir.Bir.Stmt.seq{+a, +b} None{}:
      VBP.instrs_has_data_app(WEP.WEP.spec_stmt.go(a, None{}), WEP.WEP.spec_stmt.go(b, None{}),
        VBP.stmt_has_data.go(a, None{}), VBP.stmt_has_data.go(b, None{}))
    case Ir.Bir.Stmt.set{dst, +e} None{}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(e), [Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
        VBP.expr_has_data_false(e), {==})
    case Ir.Bir.Stmt.store64{+addr, offset, +val} None{}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(addr),
        Con{WEP.WEP.i32_wrap_i64(),
          WEP.WEP.ic(WEP.WEP.spec_expr(val), [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(offset)}}])},
        VBP.expr_has_data_false(addr),
        VBP.instrs_has_data_app(WEP.WEP.spec_expr(val),
          [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, None{}, Sx.Wasm.Memarg{0, 3, Em.Emit.u32_to_w64(offset)}}],
          VBP.expr_has_data_false(val), {==}))
    case Ir.Bir.Stmt.store32{+addr, offset, +val} None{}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(addr),
        Con{WEP.WEP.i32_wrap_i64(),
          WEP.WEP.ic(WEP.WEP.spec_expr(val), [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(offset)}}])},
        VBP.expr_has_data_false(addr),
        VBP.instrs_has_data_app(WEP.WEP.spec_expr(val),
          [Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i64{}, Some{32n}, Sx.Wasm.Memarg{0, 2, Em.Emit.u32_to_w64(offset)}}],
          VBP.expr_has_data_false(val), {==}))
    case Ir.Bir.Stmt.mem_copy{+dst, +src, +len} None{}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(dst),
        Con{WEP.WEP.i32_wrap_i64(),
          WEP.WEP.ic(WEP.WEP.spec_expr(src),
            Con{WEP.WEP.i32_wrap_i64(),
              WEP.WEP.ic(WEP.WEP.spec_expr(len),
                [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.memory_copy{0, 0}])})},
        VBP.expr_has_data_false(dst),
        VBP.instrs_has_data_app(WEP.WEP.spec_expr(src),
          Con{WEP.WEP.i32_wrap_i64(),
            WEP.WEP.ic(WEP.WEP.spec_expr(len),
              [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.memory_copy{0, 0}])},
          VBP.expr_has_data_false(src),
          VBP.instrs_has_data_app(WEP.WEP.spec_expr(len),
            [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.memory_copy{0, 0}],
            VBP.expr_has_data_false(len), {==})))
    case Ir.Bir.Stmt.if{+cond, +th, +el} None{}:
      +hif: {Dc.Wasm.instrs.has_data([Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt.go(th, None{}), WEP.WEP.spec_stmt.go(el, None{})}]) == False{} : Bool} =
        VBP.bool_or_false_l(
          Bool.or(Dc.Wasm.instrs.has_data(WEP.WEP.spec_stmt.go(th, None{})), Dc.Wasm.instrs.has_data(WEP.WEP.spec_stmt.go(el, None{}))),
          False{},
          VBP.bool_or_false_l(Dc.Wasm.instrs.has_data(WEP.WEP.spec_stmt.go(th, None{})), Dc.Wasm.instrs.has_data(WEP.WEP.spec_stmt.go(el, None{})),
            VBP.stmt_has_data.go(th, None{}), VBP.stmt_has_data.go(el, None{})),
          {==})
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(cond),
        [WEP.WEP.i32_wrap_i64(),
         Sx.Wasm.Instr.if{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt.go(th, None{}), WEP.WEP.spec_stmt.go(el, None{})}],
        VBP.expr_has_data_false(cond), hif)
    case Ir.Bir.Stmt.while{+cond, +body} None{}:
      +hlp = VBP.instrs_has_data_app(WEP.WEP.spec_expr(cond),
        Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1},
          WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}])}},
        VBP.expr_has_data_false(cond),
        VBP.instrs_has_data_app(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}],
          VBP.stmt_has_data.go(body, None{}), {==}))
      %Equal.sym(Bool, Dc.Wasm.instrs.has_data(WEP.WEP.ic(WEP.WEP.spec_expr(cond),
        Con{Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i64{}}, Con{Sx.Wasm.Instr.br_if{1},
          WEP.WEP.ic(WEP.WEP.spec_stmt.go(body, None{}), [Sx.Wasm.Instr.br{0}])}})), False{}, hlp) :
        {Bool.or(Bool.or(_, False{}), False{}) == False{} : Bool}
      {==}
    case Ir.Bir.Stmt.switch{+scrut, +arms, +count, +fallback} None{}:
      +n = U32.to_nat(count)
      +inner0 = WEP.WEP.ic(WEP.WEP.spec_expr(scrut),
        [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.br_table{WEP.WEP.u32_range(n, 0), count}])
      +hbr = VBP.instrs_has_data_app(WEP.WEP.spec_expr(scrut),
        [WEP.WEP.i32_wrap_i64(), Sx.Wasm.Instr.br_table{WEP.WEP.u32_range(n, 0), count}],
        VBP.expr_has_data_false(scrut), {==})
      +harms = VBP.stmt_has_data.go(arms, Some{inner0})(hbr)
      +hinner = VBP.bool_or_false_l(
        Dc.Wasm.instrs.has_data(WEP.WEP.spec_stmt.go(arms, Some{inner0})),
        Dc.Wasm.instrs.has_data(WEP.WEP.spec_stmt.go(fallback, None{})),
        harms, VBP.stmt_has_data.go(fallback, None{}))
      %Equal.sym(Bool,
        Dc.Wasm.instrs.has_data(Con{Sx.Wasm.Instr.block{Sx.Wasm.Blocktype.empty{}, WEP.WEP.spec_stmt.go(arms, Some{inner0})},
          WEP.WEP.spec_stmt.go(fallback, None{})}),
        False{}, hinner) :
        {Bool.or(_, False{}) == False{} : Bool}
      {==}
    case Ir.Bir.Stmt.arm{_, _, _} None{}:
      {==}
    case Ir.Bir.Stmt.call{fn_idx, +args, dst} None{}:
      VBP.instrs_has_data_app(WEP.WEP.spec_exprs(args),
        [Sx.Wasm.Instr.call{fn_idx}, Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
        VBP.exprs_has_data_false(args), {==})
    case Ir.Bir.Stmt.call_ref{+fn_ref, type_idx, +args, dst} None{}:
      VBP.instrs_has_data_app(WEP.WEP.spec_exprs(args),
        WEP.WEP.ic(WEP.WEP.spec_expr(fn_ref),
          [WEP.WEP.i32_wrap_i64(),
           Sx.Wasm.Instr.table_get{0},
           Sx.Wasm.Instr.call_ref{type_idx},
           Sx.Wasm.Instr.local_set{U32.from_nat(dst)}]),
        VBP.exprs_has_data_false(args),
        VBP.instrs_has_data_app(WEP.WEP.spec_expr(fn_ref),
          [WEP.WEP.i32_wrap_i64(),
           Sx.Wasm.Instr.table_get{0},
           Sx.Wasm.Instr.call_ref{type_idx},
           Sx.Wasm.Instr.local_set{U32.from_nat(dst)}],
          VBP.expr_has_data_false(fn_ref), {==}))
    case Ir.Bir.Stmt.ret{+val} None{}:
      VBP.instrs_has_data_app(WEP.WEP.spec_expr(val), [Sx.Wasm.Instr.return{}],
        VBP.expr_has_data_false(val), {==})
    case Ir.Bir.Stmt.halt{status} None{}:
      {==}

def VBP.stmt_has_data_false(s: Ir.Bir.Stmt) ->
  {Dc.Wasm.instrs.has_data(WEP.WEP.spec_stmt(s)) == False{} : Bool}:
  VBP.stmt_has_data.go(s, None{})

def VBP.user_funcs_has_data_false(ts: List<&2, U32>, fs: List<&2, Ir.Bir.Func>) ->
  {Dc.Wasm.funcs.has_data(VBP.user_funcs_of(ts, fs)) == False{} : Bool}:
  match ts fs:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{_, +tr} Con{Ir.Bir.Func{_, _, +body, _}, +fr}:
      VBP.bool_or_false_l(
        Dc.Wasm.instrs.has_data(WEP.WEP.ic(WEP.WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])),
        Dc.Wasm.funcs.has_data(VBP.user_funcs_of(tr, fr)),
        VBP.instrs_has_data_app(WEP.WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}],
          VBP.stmt_has_data_false(body), {==}),
        VBP.user_funcs_has_data_false(tr, fr))

def VBP.linked_funcs_has_data_false(+entry_fn: U32, +ts: List<&2, U32>, +fs: List<&2, Ir.Bir.Func>) ->
  {Dc.Wasm.funcs.has_data(List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(ts, fs))) == False{} : Bool}:
  VBP.user_funcs_has_data_false(ts, fs)


# --- Top-Level Linked Module Decode (`VBP.decode_link` & `VBP.decode_link_with_table`) ---

def VBP.u32_fit_app_l(+xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>,
  h: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), List.append(&2, Word(8n), xs, ys)))) ==
      List.length(&2, Word(8n), List.append(&2, Word(8n), xs, ys)) : Nat}
) -> {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), xs))) == List.length(&2, Word(8n), xs) : Nat}:
  VBP.u32_fit_le(List.length(&2, Word(8n), xs),
    List.length(&2, Word(8n), List.append(&2, Word(8n), xs, ys)),
    VBP.len_app_le_l(Word(8n), xs, ys), h)

def VBP.u32_fit_app_r(+xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>,
  h: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), List.append(&2, Word(8n), xs, ys)))) ==
      List.length(&2, Word(8n), List.append(&2, Word(8n), xs, ys)) : Nat}
) -> {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), ys))) == List.length(&2, Word(8n), ys) : Nat}:
  VBP.u32_fit_le(List.length(&2, Word(8n), ys),
    List.length(&2, Word(8n), List.append(&2, Word(8n), xs, ys)),
    VBP.len_app_le_r(Word(8n), xs, ys), h)

def VBP.len_section_vec_ge.of(+id: U32, +n: U32, +items: List<&2, Word(8n)>,
  u: Sigma<Word(8n), h => Sigma<List<&2, Word(8n)>, t => {Em.Emit.uleb(n) == Con{h, t} : List<&2, Word(8n)>}>>
) -> {Nat.is_le(List.length(&2, Word(8n), Em.Emit.vec(n, items)),
                List.length(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items)))) == True{} : Bool}:
  match u:
    case Tuple{+h, Tuple{+t, eu}}:
      +eb: {Em.Emit.vec(n, items) == Con{h, List.append(&2, Word(8n), t, items)} : List<&2, Word(8n)>} =
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, x => Em.Emit.cat(x, items), Em.Emit.uleb(n), Con{h, t}, eu)
      %Equal.sym(List<&2, Word(8n)>, Em.Emit.vec(n, items), Con{h, List.append(&2, Word(8n), t, items)}, eb) :
        {Nat.is_le(List.length(&2, Word(8n), _), List.length(&2, Word(8n), Em.Emit.section(id, _))) == True{} : Bool}
      +body = {Con{h, List.append(&2, Word(8n), t, items)} : List<&2, Word(8n)>}
      VBP.nat_le_trans(List.length(&2, Word(8n), body), List.length(&2, Word(8n), Em.Emit.sized(body)),
        1n+List.length(&2, Word(8n), Em.Emit.sized(body)),
        VBP.len_app_le_r(Word(8n), Em.Emit.uleb(Em.Emit.len(Word(8n), body)), body),
        VBP.nat_le_succ(List.length(&2, Word(8n), Em.Emit.sized(body))))

def VBP.u32_fit_section_vec(+id: U32, +n: U32, +items: List<&2, Word(8n)>,
  h: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items))))) ==
      List.length(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items))) : Nat}
) -> {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), Em.Emit.vec(n, items)))) ==
      List.length(&2, Word(8n), Em.Emit.vec(n, items)) : Nat}:
  VBP.u32_fit_le(List.length(&2, Word(8n), Em.Emit.vec(n, items)),
    List.length(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items))),
    VBP.len_section_vec_ge.of(id, n, items, VBP.uleb_nonempty(n)), h)

def VBP.u32_fit_section_cons(+id: U32, +h0: Word(8n), +t0: List<&2, Word(8n)>,
  h: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), Em.Emit.section(id, Con{h0, t0})))) ==
      List.length(&2, Word(8n), Em.Emit.section(id, Con{h0, t0})) : Nat}
) -> {U32.to_nat(Em.Emit.len(Word(8n), Con{h0, t0})) == List.length(&2, Word(8n), Con{h0, t0}) : Nat}:
  +body = {Con{h0, t0} : List<&2, Word(8n)>}
  +hle = VBP.nat_le_trans(List.length(&2, Word(8n), body), List.length(&2, Word(8n), Em.Emit.sized(body)),
    1n+List.length(&2, Word(8n), Em.Emit.sized(body)),
    VBP.len_app_le_r(Word(8n), Em.Emit.uleb(Em.Emit.len(Word(8n), body)), body),
    VBP.nat_le_succ(List.length(&2, Word(8n), Em.Emit.sized(body))))
  VBP.u32_fit_to_emit_len(Word(8n), body, VBP.u32_fit_le(List.length(&2, Word(8n), body),
    List.length(&2, Word(8n), Em.Emit.section(id, body)), hle, h))

def VBP.decode_sections_nil(f: Nat) ->
  {Dc.Wasm.decode.sections(f, Nil{}) == Some{Nil{}} : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  match f:
    case 0n: {==}
    case 1n+_: {==}

def VBP.name_section_sub1(+names: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  Con{Em.Emit.b(1), Em.Emit.sized(Em.Emit.vec(Em.Emit.len(List<&2, Word(8n)>, names), Em.Emit.name.entries(names, 0)))}

def VBP.name_section_body(+names: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  Em.Emit.cat(Em.Emit.sized([Em.Emit.b(110), Em.Emit.b(97), Em.Emit.b(109), Em.Emit.b(101)]), VBP.name_section_sub1(names))

def VBP.export_section_len_ge9() ->
  {Nat.is_le(9n, List.length(&2, Word(8n), Em.Emit.export_section())) == True{} : Bool}:
  {==}

def VBP.decode_section_vec_step.of(
  +f: Nat, +id: U32, +n: U32, +items: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>,
  +secs: List<&2, Dc.Wasm.Section>,
  w: Sigma<Word(8n), b0 => Sigma<List<&2, Word(8n)>, bs0 =>
       Sigma<{Em.Emit.section(id, Em.Emit.vec(n, items)) == Con{b0, bs0} : List<&2, Word(8n)>}, _ =>
             {Dc.Wasm.decode.section(List.append(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items)), rest)) ==
              Some{Dc.Wasm.Decoded{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Em.Emit.vec(n, items)}, rest}}
                : Maybe<&2, Dc.Wasm.Decoded<Dc.Wasm.Section>>}>>>,
  hrest: {Dc.Wasm.decode.sections(f, rest) == Some{secs} : Maybe<&2, List<&2, Dc.Wasm.Section>>}
) -> {Dc.Wasm.decode.sections(1n+f, List.append(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items)), rest)) ==
      Some{Con{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Em.Emit.vec(n, items)}, secs}}
        : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  match w:
    case Tuple{+b0, Tuple{+bs0, Tuple{es, edec}}}:
      Equal.trans(Maybe<&2, List<&2, Dc.Wasm.Section>>,
        Dc.Wasm.decode.sections(1n+f, List.append(&2, Word(8n), Em.Emit.section(id, Em.Emit.vec(n, items)), rest)),
        Dc.Wasm.decode.sections.cons(Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Em.Emit.vec(n, items)}, Dc.Wasm.decode.sections(f, rest)),
        Some{Con{Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Em.Emit.vec(n, items)}, secs}},
        VBP.decode_sections_step_sec(f, Em.Emit.section(id, Em.Emit.vec(n, items)), rest,
          Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Em.Emit.vec(n, items)}, b0, bs0, es, edec),
        Equal.cong(Maybe<&2, List<&2, Dc.Wasm.Section>>, Maybe<&2, List<&2, Dc.Wasm.Section>>,
          m => Dc.Wasm.decode.sections.cons(Dc.Wasm.Section{Word.to_nat(8n, Em.Emit.b(id)), Em.Emit.vec(n, items)}, m),
          Dc.Wasm.decode.sections(f, rest), Some{secs}, hrest))

def VBP.decode_sections_name(
  +f: Nat, +names: List<&2, List<&2, Word(8n)>>,
  hfit: {U32.to_nat(Em.Emit.len(Word(8n), VBP.name_section_body(names))) == List.length(&2, Word(8n), VBP.name_section_body(names)) : Nat}
) -> {Dc.Wasm.decode.sections(1n+f, List.append(&2, Word(8n), Em.Emit.name_section(names), Nil{})) ==
      Some{[Dc.Wasm.Section{0n, VBP.name_section_body(names)}]} : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  +nb = VBP.name_section_body(names)
  +edec = VBP.decode_section_cons(0, Em.Emit.b(4),
    Con{Em.Emit.b(110), Con{Em.Emit.b(97), Con{Em.Emit.b(109), Con{Em.Emit.b(101), VBP.name_section_sub1(names)}}}}, Nil{}, hfit)
  Equal.trans(Maybe<&2, List<&2, Dc.Wasm.Section>>,
    Dc.Wasm.decode.sections(1n+f, List.append(&2, Word(8n), Em.Emit.name_section(names), Nil{})),
    Dc.Wasm.decode.sections.cons(Dc.Wasm.Section{0n, nb}, Dc.Wasm.decode.sections(f, Nil{})),
    Some{[Dc.Wasm.Section{0n, nb}]},
    VBP.decode_sections_step(f, Em.Emit.b(0), Em.Emit.sized(nb), Nil{}, Dc.Wasm.Section{0n, nb}, edec),
    Equal.cong(Maybe<&2, List<&2, Dc.Wasm.Section>>, Maybe<&2, List<&2, Dc.Wasm.Section>>,
      m => Dc.Wasm.decode.sections.cons(Dc.Wasm.Section{0n, nb}, m),
      Dc.Wasm.decode.sections(f, Nil{}), Some{Nil{}}, VBP.decode_sections_nil(f)))

def VBP.decode_sections_7.of(
  +fu: Nat, +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +ts: List<&2, U32>, +fs: List<&2, Ir.Bir.Func>, +names: List<&2, List<&2, Word(8n)>>,
  +rest: List<&2, Word(8n)>,
  erest: {rest ==
    List.append(&2, Word(8n), Em.Emit.section(1, VBP.type_section_body(extra_arity)),
    List.append(&2, Word(8n), Em.Emit.section(3, VBP.func_section_body(ts)),
    List.append(&2, Word(8n), Em.Emit.section(5, VBP.memory_section_body(min_pages)),
    List.append(&2, Word(8n), Em.Emit.section(6, VBP.global_section_body(min_pages)),
    List.append(&2, Word(8n), Em.Emit.section(7, VBP.export_section_body()),
    List.append(&2, Word(8n), Em.Emit.section(10, VBP.code_section_body(entry_fn, fs)),
    List.append(&2, Word(8n), Em.Emit.name_section(names), Nil{}))))))) : List<&2, Word(8n)>},
  diff: Sigma<Nat, d => {Nat.add(7n, d) == fu : Nat}>,
  hf1: {U32.to_nat(Em.Emit.len(Word(8n), VBP.type_section_body(extra_arity))) == List.length(&2, Word(8n), VBP.type_section_body(extra_arity)) : Nat},
  hf3: {U32.to_nat(Em.Emit.len(Word(8n), VBP.func_section_body(ts))) == List.length(&2, Word(8n), VBP.func_section_body(ts)) : Nat},
  hf5: {U32.to_nat(Em.Emit.len(Word(8n), VBP.memory_section_body(min_pages))) == List.length(&2, Word(8n), VBP.memory_section_body(min_pages)) : Nat},
  hf6: {U32.to_nat(Em.Emit.len(Word(8n), VBP.global_section_body(min_pages))) == List.length(&2, Word(8n), VBP.global_section_body(min_pages)) : Nat},
  hf10: {U32.to_nat(Em.Emit.len(Word(8n), VBP.code_section_body(entry_fn, fs))) == List.length(&2, Word(8n), VBP.code_section_body(entry_fn, fs)) : Nat},
  hf0: {U32.to_nat(Em.Emit.len(Word(8n), VBP.name_section_body(names))) == List.length(&2, Word(8n), VBP.name_section_body(names)) : Nat}
) -> {Dc.Wasm.decode.sections(fu, rest) ==
      Some{[
        Dc.Wasm.Section{1n, VBP.type_section_body(extra_arity)},
        Dc.Wasm.Section{3n, VBP.func_section_body(ts)},
        Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)},
        Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)},
        Dc.Wasm.Section{7n, VBP.export_section_body()},
        Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)},
        Dc.Wasm.Section{0n, VBP.name_section_body(names)}
      ]} : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  match diff:
    case Tuple{+d, ed}:
      +all_bodies = List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), VBP.emit_funcs(fs))
      +r0 = List.append(&2, Word(8n), Em.Emit.name_section(names), Nil{})
      +r10 = List.append(&2, Word(8n), Em.Emit.section(10, VBP.code_section_body(entry_fn, fs)), r0)
      +r7 = List.append(&2, Word(8n), Em.Emit.section(7, VBP.export_section_body()), r10)
      +r6 = List.append(&2, Word(8n), Em.Emit.section(6, VBP.global_section_body(min_pages)), r7)
      +r5 = List.append(&2, Word(8n), Em.Emit.section(5, VBP.memory_section_body(min_pages)), r6)
      +r3 = List.append(&2, Word(8n), Em.Emit.section(3, VBP.func_section_body(ts)), r5)
      +s0 = VBP.decode_sections_name(d, names, hf0)
      +s10 = VBP.decode_section_vec_step.of(1n+d, 10, Em.Emit.len(List<&2, Word(8n)>, all_bodies), Em.Emit.concat(all_bodies), r0,
        [Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(10, Em.Emit.len(List<&2, Word(8n)>, all_bodies), Em.Emit.concat(all_bodies), r0, hf10), s0)
      +s7 = VBP.decode_section_vec_step.of(2n+d, 7, 3,
        Em.Emit.cat(Em.Emit.cat(Em.Emit.sized(Em.Emit.name.memory()), [Em.Emit.b(2), Em.Emit.b(0)]),
          Em.Emit.cat(Em.Emit.cat(Em.Emit.sized(Em.Emit.name.alloc()), [Em.Emit.b(0), Em.Emit.b(0)]),
            Em.Emit.cat(Em.Emit.sized(Em.Emit.name.run()), [Em.Emit.b(0), Em.Emit.b(1)]))),
        r10,
        [Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(7, 3,
          Em.Emit.cat(Em.Emit.cat(Em.Emit.sized(Em.Emit.name.memory()), [Em.Emit.b(2), Em.Emit.b(0)]),
            Em.Emit.cat(Em.Emit.cat(Em.Emit.sized(Em.Emit.name.alloc()), [Em.Emit.b(0), Em.Emit.b(0)]),
              Em.Emit.cat(Em.Emit.sized(Em.Emit.name.run()), [Em.Emit.b(0), Em.Emit.b(1)]))),
          r10, {==}), s10)
      +g0 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(65536)), [Em.Emit.b(11)]))
      +g1 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(U32.shln(min_pages, 16n))), [Em.Emit.b(11)]))
      +g2 = {[Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
      +g3 = {[Em.Emit.b(127), Em.Emit.b(1), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
      +gs_items = Em.Emit.cat(g0, Em.Emit.cat(g1, Em.Emit.cat(g2, g3)))
      +s6 = VBP.decode_section_vec_step.of(3n+d, 6, 4, gs_items, r7,
        [Dc.Wasm.Section{7n, VBP.export_section_body()}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(6, 4, gs_items, r7, hf6), s7)
      +s5 = VBP.decode_section_vec_step.of(4n+d, 5, 1, Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)}, r6,
        [Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)}, Dc.Wasm.Section{7n, VBP.export_section_body()}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(5, 1, Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)}, r6, hf5), s6)
      +s3 = VBP.decode_section_vec_step.of(5n+d, 3, Em.Emit.len(U32, ts), Em.Emit.concat(Em.Emit.map_uleb(ts)), r5,
        [Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)}, Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)}, Dc.Wasm.Section{7n, VBP.export_section_body()}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(3, Em.Emit.len(U32, ts), Em.Emit.concat(Em.Emit.map_uleb(ts)), r5, hf3), s5)
      +s1 = VBP.decode_section_vec_step.of(6n+d, 1, U32.from_nat(6n+extra_arity), VBP.type_section_items(extra_arity), r3,
        [Dc.Wasm.Section{3n, VBP.func_section_body(ts)}, Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)}, Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)}, Dc.Wasm.Section{7n, VBP.export_section_body()}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(1, U32.from_nat(6n+extra_arity), VBP.type_section_items(extra_arity), r3, hf1), s3)
      %ed : {Dc.Wasm.decode.sections(_, rest) ==
             Some{[
               Dc.Wasm.Section{1n, VBP.type_section_body(extra_arity)},
               Dc.Wasm.Section{3n, VBP.func_section_body(ts)},
               Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)},
               Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)},
               Dc.Wasm.Section{7n, VBP.export_section_body()},
               Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)},
               Dc.Wasm.Section{0n, VBP.name_section_body(names)}
             ]} : Maybe<&2, List<&2, Dc.Wasm.Section>>}
      %Equal.sym(List<&2, Word(8n)>, rest, List.append(&2, Word(8n), Em.Emit.section(1, VBP.type_section_body(extra_arity)), r3), erest) :
        {Dc.Wasm.decode.sections(7n+d, _) ==
         Some{[
           Dc.Wasm.Section{1n, VBP.type_section_body(extra_arity)},
           Dc.Wasm.Section{3n, VBP.func_section_body(ts)},
           Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)},
           Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)},
           Dc.Wasm.Section{7n, VBP.export_section_body()},
           Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)},
           Dc.Wasm.Section{0n, VBP.name_section_body(names)}
         ]} : Maybe<&2, List<&2, Dc.Wasm.Section>>}
      s1

def VBP.linked_module(
  extra_arity: Nat, +min_pages: U32, entry_fn: U32,
  tables: List<&2, Sx.Wasm.Table>, elems: List<&2, Sx.Wasm.Elem>,
  user_types: List<&2, U32>, user_funcs: List<&2, Ir.Bir.Func>
) -> Sx.Wasm.Module:
  Sx.Wasm.Module{
    VBP.linked_types(extra_arity),
    List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(user_types, user_funcs)),
    tables,
    [VBP.linked_mem(min_pages)],
    VBP.linked_globals(min_pages),
    [],
    elems,
    [],
    None{},
    VBP.linked_exports()
  }

def VBP.linked_module_with_table(
  extra_arity: Nat, min_pages: U32, entry_fn: U32,
  closure_fns: List<&2, U32>,
  user_types: List<&2, U32>, user_funcs: List<&2, Ir.Bir.Func>
) -> Sx.Wasm.Module:
  match closure_fns:
    case Nil{}:
      VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)
    case Con{+h, +t}:
      VBP.linked_module(extra_arity, min_pages, entry_fn,
        [VBP.closure_table(Em.Emit.len(U32, Con{h, t}))],
        [VBP.closure_elem(Con{h, t})],
        user_types, user_funcs)

# PUBLIC THEOREM 5: Universal Wasm 3.0 binary decode for ANY `Emit.link` module!
def VBP.decode_link(
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              Rt.Rt.bodies(entry_fn), units, names)) : Nat}
) -> {Dc.Wasm.decode.module(
        Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          Rt.Rt.bodies(entry_fn), units, names)) ==
      Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)}
        : Maybe<&2, Sx.Wasm.Module>}:
  +ts = List.append(&2, U32, Rt.Rt.type_indices(), user_types)
  +all_bodies = List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), VBP.emit_funcs(user_funcs))
  +s0 = Em.Emit.name_section(names)
  +s10 = Em.Emit.section(10, VBP.code_section_body(entry_fn, user_funcs))
  +s7 = Em.Emit.export_section()
  +s6 = Em.Emit.global_section(min_pages)
  +s5 = Em.Emit.memory_section(min_pages)
  +s3 = Em.Emit.func_section(ts)
  +s1 = Em.Emit.type_section(3n+extra_arity)
  +r0 = List.append(&2, Word(8n), s0, Nil{})
  +r10 = List.append(&2, Word(8n), s10, r0)
  +r7 = List.append(&2, Word(8n), s7, r10)
  +r6 = List.append(&2, Word(8n), s6, r7)
  +r5 = List.append(&2, Word(8n), s5, r6)
  +r3 = List.append(&2, Word(8n), s3, r5)
  +rest = List.append(&2, Word(8n), s1, r3)
  +emod: {Em.Emit.link(3n+extra_arity, min_pages, ts, Rt.Rt.bodies(entry_fn), units, names) ==
          List.append(&2, Word(8n), Em.Emit.magic(), rest) : List<&2, Word(8n)>} =
    Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>,
      uc => Em.Emit.concat([Em.Emit.magic(), s1, s3, s5, s6, s7,
        Em.Emit.section(10, Em.Emit.vec(
          Em.Emit.len(List<&2, Word(8n)>, List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), uc)),
          Em.Emit.concat(List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), uc)))), s0]),
      Em.Emit.unit_codes(units), VBP.emit_funcs(user_funcs), hcodes)
  +hfit_m: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.magic(), rest)))) ==
            List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.magic(), rest)) : Nat} =
    (%emod : {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), _))) == List.length(&2, Word(8n), _) : Nat}; hfit)
  +hfit_rest = VBP.u32_fit_app_r(Em.Emit.magic(), rest, hfit_m)
  +hfit_s1 = VBP.u32_fit_app_l(s1, r3, hfit_rest)
  +hfit_r3 = VBP.u32_fit_app_r(s1, r3, hfit_rest)
  +hfit_s3 = VBP.u32_fit_app_l(s3, r5, hfit_r3)
  +hfit_r5 = VBP.u32_fit_app_r(s3, r5, hfit_r3)
  +hfit_s5 = VBP.u32_fit_app_l(s5, r6, hfit_r5)
  +hfit_r6 = VBP.u32_fit_app_r(s5, r6, hfit_r5)
  +hfit_s6 = VBP.u32_fit_app_l(s6, r7, hfit_r6)
  +hfit_r7 = VBP.u32_fit_app_r(s6, r7, hfit_r6)
  +hfit_r10 = VBP.u32_fit_app_r(s7, r10, hfit_r7)
  +hfit_s10 = VBP.u32_fit_app_l(s10, r0, hfit_r10)
  +hfit_r0 = VBP.u32_fit_app_r(s10, r0, hfit_r10)
  +hfit_s0 = VBP.u32_fit_app_l(s0, Nil{}, hfit_r0)
  +hfit_b1 = VBP.u32_fit_section_vec(1, U32.from_nat(6n+extra_arity), VBP.type_section_items(extra_arity), hfit_s1)
  +hfit_b3 = VBP.u32_fit_section_vec(3, Em.Emit.len(U32, ts), Em.Emit.concat(Em.Emit.map_uleb(ts)), hfit_s3)
  +hfit_b5 = VBP.u32_fit_section_vec(5, 1, Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)}, hfit_s5)
  +g0 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(65536)), [Em.Emit.b(11)]))
  +g1 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(U32.shln(min_pages, 16n))), [Em.Emit.b(11)]))
  +g2 = {[Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
  +g3 = {[Em.Emit.b(127), Em.Emit.b(1), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
  +hfit_b6 = VBP.u32_fit_section_vec(6, 4, Em.Emit.cat(g0, Em.Emit.cat(g1, Em.Emit.cat(g2, g3))), hfit_s6)
  +hfit_b10 = VBP.u32_fit_section_vec(10, Em.Emit.len(List<&2, Word(8n)>, all_bodies), Em.Emit.concat(all_bodies), hfit_s10)
  +hf0 = VBP.u32_fit_section_cons(0, Em.Emit.b(4),
    Con{Em.Emit.b(110), Con{Em.Emit.b(97), Con{Em.Emit.b(109), Con{Em.Emit.b(101), VBP.name_section_sub1(names)}}}}, hfit_s0)
  +hle7 = VBP.nat_le_trans(7n, List.length(&2, Word(8n), s7), List.length(&2, Word(8n), rest),
    VBP.nat_le_trans(7n, 9n, List.length(&2, Word(8n), s7), {==}, VBP.export_section_len_ge9()),
    VBP.nat_le_trans(List.length(&2, Word(8n), s7), List.length(&2, Word(8n), r7), List.length(&2, Word(8n), rest),
      VBP.len_app_le_l(Word(8n), s7, r10),
      VBP.nat_le_trans(List.length(&2, Word(8n), r7), List.length(&2, Word(8n), r6), List.length(&2, Word(8n), rest),
        VBP.len_app_le_r(Word(8n), s6, r7),
        VBP.nat_le_trans(List.length(&2, Word(8n), r6), List.length(&2, Word(8n), r5), List.length(&2, Word(8n), rest),
          VBP.len_app_le_r(Word(8n), s5, r6),
          VBP.nat_le_trans(List.length(&2, Word(8n), r5), List.length(&2, Word(8n), r3), List.length(&2, Word(8n), rest),
            VBP.len_app_le_r(Word(8n), s3, r5),
            VBP.len_app_le_r(Word(8n), s1, r3))))))
  +esecs = VBP.decode_sections_7.of(List.length(&2, Word(8n), rest), extra_arity, min_pages, entry_fn, ts, user_funcs, names, rest, {==},
    VBP.nat_le_diff(7n, List.length(&2, Word(8n), rest), hle7),
    VBP.u32_fit_to_emit_len(Word(8n), VBP.type_section_body(extra_arity), hfit_b1),
    VBP.u32_fit_to_emit_len(Word(8n), VBP.func_section_body(ts), hfit_b3),
    VBP.u32_fit_to_emit_len(Word(8n), VBP.memory_section_body(min_pages), hfit_b5),
    VBP.u32_fit_to_emit_len(Word(8n), VBP.global_section_body(min_pages), hfit_b6),
    VBP.u32_fit_to_emit_len(Word(8n), VBP.code_section_body(entry_fn, user_funcs), hfit_b10),
    hf0)
  %Equal.sym(List<&2, Word(8n)>,
    Em.Emit.link(3n+extra_arity, min_pages, ts, Rt.Rt.bodies(entry_fn), units, names),
    List.append(&2, Word(8n), Em.Emit.magic(), rest), emod) :
    {Dc.Wasm.decode.module(_) == Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)}
       : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Dc.Wasm.Section>>,
    Dc.Wasm.decode.sections(List.length(&2, Word(8n), rest), rest),
    Some{[
      Dc.Wasm.Section{1n, VBP.type_section_body(extra_arity)},
      Dc.Wasm.Section{3n, VBP.func_section_body(ts)},
      Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)},
      Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)},
      Dc.Wasm.Section{7n, VBP.export_section_body()},
      Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, user_funcs)},
      Dc.Wasm.Section{0n, VBP.name_section_body(names)}
    ]}, esecs) :
    {Dc.Wasm.decode.module.sections(_) == Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)}
       : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Functype>>,
    Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), Some{VBP.type_section_body(extra_arity)}),
    Some{VBP.linked_types(extra_arity)}, VBP.decode_type_section_part(extra_arity, hfit_b1)) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Functype>, Sx.Wasm.Module, _, ts0 =>
     Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{VBP.func_section_body(ts)}), idx =>
     Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{VBP.memory_section_body(min_pages)}), mems =>
     Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}), gs =>
     Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}), es =>
     Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
     Dc.Wasm.module.of(ts0, idx, Nil{}, mems, Nil{}, gs, es, None{}, Nil{}, None{}, cs, Nil{}))))))) ==
     Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, U32>>,
    Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{VBP.func_section_body(ts)}),
    Some{ts}, VBP.decode_func_section_part(ts, hfit_b3)) :
    {Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module, _, idx =>
     Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{VBP.memory_section_body(min_pages)}), mems =>
     Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}), gs =>
     Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}), es =>
     Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
     Dc.Wasm.module.of(VBP.linked_types(extra_arity), idx, Nil{}, mems, Nil{}, gs, es, None{}, Nil{}, None{}, cs, Nil{})))))) ==
     Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Memtype>>,
    Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{VBP.memory_section_body(min_pages)}),
    Some{[VBP.linked_mem(min_pages)]}, VBP.decode_memory_section_part(min_pages)) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module, _, mems =>
     Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}), gs =>
     Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}), es =>
     Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
     Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, Nil{}, mems, Nil{}, gs, es, None{}, Nil{}, None{}, cs, Nil{}))))) ==
     Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Global>>,
    Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}),
    Some{VBP.linked_globals(min_pages)}, VBP.decode_global_section_part(min_pages)) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module, _, gs =>
     Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}), es =>
     Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
     Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, Nil{}, [VBP.linked_mem(min_pages)], Nil{}, gs, es, None{}, Nil{}, None{}, cs, Nil{})))) ==
     Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Export>>,
    Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}),
    Some{VBP.linked_exports()}, VBP.decode_export_section_part()) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module, _, es =>
     Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
       Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
     Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, Nil{}, [VBP.linked_mem(min_pages)], Nil{}, VBP.linked_globals(min_pages), es, None{}, Nil{}, None{}, cs, Nil{}))) ==
     Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Dc.Wasm.Code>>,
    Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}),
    Some{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(user_funcs))},
    VBP.decode_code_section_part(entry_fn, user_funcs, hok, hfit_b10)) :
    {Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module, _, cs =>
     Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, Nil{}, [VBP.linked_mem(min_pages)], Nil{}, VBP.linked_globals(min_pages), VBP.linked_exports(), None{}, Nil{}, None{}, cs, Nil{})) ==
     Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Func>>,
    Dc.Wasm.funcs.of(ts, List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(user_funcs))),
    Some{List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(user_types, user_funcs))},
    VBP.funcs_of_linked(entry_fn, user_types, user_funcs, hlen)) :
    {Maybe.bind(&2, List<&2, Sx.Wasm.Func>, Sx.Wasm.Module, _, +fs0 =>
       Dc.Wasm.keep(Sx.Wasm.Module, Dc.Wasm.datacount.is_ok(None{}, Nil{}, fs0),
         Sx.Wasm.Module{VBP.linked_types(extra_arity), fs0, Nil{}, [VBP.linked_mem(min_pages)], VBP.linked_globals(min_pages), Nil{}, Nil{}, Nil{}, None{}, VBP.linked_exports()})) ==
     Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)} : Maybe<&2, Sx.Wasm.Module>}
  %Equal.sym(Bool,
    Dc.Wasm.funcs.has_data(List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(user_types, user_funcs))),
    False{}, VBP.linked_funcs_has_data_false(entry_fn, user_types, user_funcs)) :
    {Dc.Wasm.keep(Sx.Wasm.Module, Bool.not(_), VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)) ==
     Some{VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)} : Maybe<&2, Sx.Wasm.Module>}
  {==}

def VBP.decode_sections_9.of(
  +fu: Nat, +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +ts: List<&2, U32>, +ch: U32, +ct: List<&2, U32>, +fs: List<&2, Ir.Bir.Func>, +names: List<&2, List<&2, Word(8n)>>,
  +rest: List<&2, Word(8n)>,
  erest: {rest ==
    List.append(&2, Word(8n), Em.Emit.section(1, VBP.type_section_body(extra_arity)),
    List.append(&2, Word(8n), Em.Emit.section(3, VBP.func_section_body(ts)),
    List.append(&2, Word(8n), Em.Emit.section(4, VBP.table_section_body(Em.Emit.len(U32, Con{ch, ct}))),
    List.append(&2, Word(8n), Em.Emit.section(5, VBP.memory_section_body(min_pages)),
    List.append(&2, Word(8n), Em.Emit.section(6, VBP.global_section_body(min_pages)),
    List.append(&2, Word(8n), Em.Emit.section(7, VBP.export_section_body()),
    List.append(&2, Word(8n), Em.Emit.section(9, VBP.elem_section_body(Con{ch, ct})),
    List.append(&2, Word(8n), Em.Emit.section(10, VBP.code_section_body(entry_fn, fs)),
    List.append(&2, Word(8n), Em.Emit.name_section(names), Nil{}))))))))) : List<&2, Word(8n)>},
  diff: Sigma<Nat, d => {Nat.add(9n, d) == fu : Nat}>,
  hf1: {U32.to_nat(Em.Emit.len(Word(8n), VBP.type_section_body(extra_arity))) == List.length(&2, Word(8n), VBP.type_section_body(extra_arity)) : Nat},
  hf3: {U32.to_nat(Em.Emit.len(Word(8n), VBP.func_section_body(ts))) == List.length(&2, Word(8n), VBP.func_section_body(ts)) : Nat},
  hf4: {U32.to_nat(Em.Emit.len(Word(8n), VBP.table_section_body(Em.Emit.len(U32, Con{ch, ct})))) == List.length(&2, Word(8n), VBP.table_section_body(Em.Emit.len(U32, Con{ch, ct}))) : Nat},
  hf5: {U32.to_nat(Em.Emit.len(Word(8n), VBP.memory_section_body(min_pages))) == List.length(&2, Word(8n), VBP.memory_section_body(min_pages)) : Nat},
  hf6: {U32.to_nat(Em.Emit.len(Word(8n), VBP.global_section_body(min_pages))) == List.length(&2, Word(8n), VBP.global_section_body(min_pages)) : Nat},
  hf9: {U32.to_nat(Em.Emit.len(Word(8n), VBP.elem_section_body(Con{ch, ct}))) == List.length(&2, Word(8n), VBP.elem_section_body(Con{ch, ct})) : Nat},
  hf10: {U32.to_nat(Em.Emit.len(Word(8n), VBP.code_section_body(entry_fn, fs))) == List.length(&2, Word(8n), VBP.code_section_body(entry_fn, fs)) : Nat},
  hf0: {U32.to_nat(Em.Emit.len(Word(8n), VBP.name_section_body(names))) == List.length(&2, Word(8n), VBP.name_section_body(names)) : Nat}
) -> {Dc.Wasm.decode.sections(fu, rest) ==
      Some{[
        Dc.Wasm.Section{1n, VBP.type_section_body(extra_arity)},
        Dc.Wasm.Section{3n, VBP.func_section_body(ts)},
        Dc.Wasm.Section{4n, VBP.table_section_body(Em.Emit.len(U32, Con{ch, ct}))},
        Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)},
        Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)},
        Dc.Wasm.Section{7n, VBP.export_section_body()},
        Dc.Wasm.Section{9n, VBP.elem_section_body(Con{ch, ct})},
        Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)},
        Dc.Wasm.Section{0n, VBP.name_section_body(names)}
      ]} : Maybe<&2, List<&2, Dc.Wasm.Section>>}:
  match diff:
    case Tuple{+d, ed}:
      +fns = {Con{ch, ct} : List<&2, U32>}
      +ncl = Em.Emit.len(U32, fns)
      +all_bodies = List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), VBP.emit_funcs(fs))
      +r0 = List.append(&2, Word(8n), Em.Emit.name_section(names), Nil{})
      +r10 = List.append(&2, Word(8n), Em.Emit.section(10, VBP.code_section_body(entry_fn, fs)), r0)
      +r9 = List.append(&2, Word(8n), Em.Emit.section(9, VBP.elem_section_body(fns)), r10)
      +r7 = List.append(&2, Word(8n), Em.Emit.section(7, VBP.export_section_body()), r9)
      +r6 = List.append(&2, Word(8n), Em.Emit.section(6, VBP.global_section_body(min_pages)), r7)
      +r5 = List.append(&2, Word(8n), Em.Emit.section(5, VBP.memory_section_body(min_pages)), r6)
      +r4 = List.append(&2, Word(8n), Em.Emit.section(4, VBP.table_section_body(ncl)), r5)
      +r3 = List.append(&2, Word(8n), Em.Emit.section(3, VBP.func_section_body(ts)), r4)
      +s0 = VBP.decode_sections_name(d, names, hf0)
      +s10 = VBP.decode_section_vec_step.of(1n+d, 10, Em.Emit.len(List<&2, Word(8n)>, all_bodies), Em.Emit.concat(all_bodies), r0,
        [Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(10, Em.Emit.len(List<&2, Word(8n)>, all_bodies), Em.Emit.concat(all_bodies), r0, hf10), s0)
      +seg = Em.Emit.cat([Em.Emit.b(6), Em.Emit.b(0), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(99), Em.Emit.b(4)],
        Em.Emit.vec(ncl, ET.EmitTable.ref_func_exprs(fns)))
      +s9 = VBP.decode_section_vec_step.of(2n+d, 9, 1, seg, r10,
        [Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(9, 1, seg, r10, hf9), s10)
      +exp_items = Em.Emit.cat(Em.Emit.cat(Em.Emit.sized(Em.Emit.name.memory()), [Em.Emit.b(2), Em.Emit.b(0)]),
        Em.Emit.cat(Em.Emit.cat(Em.Emit.sized(Em.Emit.name.alloc()), [Em.Emit.b(0), Em.Emit.b(0)]),
          Em.Emit.cat(Em.Emit.sized(Em.Emit.name.run()), [Em.Emit.b(0), Em.Emit.b(1)])))
      +s7 = VBP.decode_section_vec_step.of(3n+d, 7, 3, exp_items, r9,
        [Dc.Wasm.Section{9n, VBP.elem_section_body(fns)}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(7, 3, exp_items, r9, {==}), s9)
      +g0 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(65536)), [Em.Emit.b(11)]))
      +g1 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(U32.shln(min_pages, 16n))), [Em.Emit.b(11)]))
      +g2 = {[Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
      +g3 = {[Em.Emit.b(127), Em.Emit.b(1), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
      +gs_items = Em.Emit.cat(g0, Em.Emit.cat(g1, Em.Emit.cat(g2, g3)))
      +s6 = VBP.decode_section_vec_step.of(4n+d, 6, 4, gs_items, r7,
        [Dc.Wasm.Section{7n, VBP.export_section_body()}, Dc.Wasm.Section{9n, VBP.elem_section_body(fns)}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(6, 4, gs_items, r7, hf6), s7)
      +s5 = VBP.decode_section_vec_step.of(5n+d, 5, 1, Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)}, r6,
        [Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)}, Dc.Wasm.Section{7n, VBP.export_section_body()}, Dc.Wasm.Section{9n, VBP.elem_section_body(fns)}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(5, 1, Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)}, r6, hf5), s6)
      +s4 = VBP.decode_section_vec_step.of(6n+d, 4, 1, Em.Emit.cat([Em.Emit.b(99), Em.Emit.b(4), Em.Emit.b(0)], Em.Emit.uleb(ncl)), r5,
        [Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)}, Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)}, Dc.Wasm.Section{7n, VBP.export_section_body()}, Dc.Wasm.Section{9n, VBP.elem_section_body(fns)}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(4, 1, Em.Emit.cat([Em.Emit.b(99), Em.Emit.b(4), Em.Emit.b(0)], Em.Emit.uleb(ncl)), r5, hf4), s5)
      +s3 = VBP.decode_section_vec_step.of(7n+d, 3, Em.Emit.len(U32, ts), Em.Emit.concat(Em.Emit.map_uleb(ts)), r4,
        [Dc.Wasm.Section{4n, VBP.table_section_body(ncl)}, Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)}, Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)}, Dc.Wasm.Section{7n, VBP.export_section_body()}, Dc.Wasm.Section{9n, VBP.elem_section_body(fns)}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(3, Em.Emit.len(U32, ts), Em.Emit.concat(Em.Emit.map_uleb(ts)), r4, hf3), s4)
      +s1 = VBP.decode_section_vec_step.of(8n+d, 1, U32.from_nat(6n+extra_arity), VBP.type_section_items(extra_arity), r3,
        [Dc.Wasm.Section{3n, VBP.func_section_body(ts)}, Dc.Wasm.Section{4n, VBP.table_section_body(ncl)}, Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)}, Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)}, Dc.Wasm.Section{7n, VBP.export_section_body()}, Dc.Wasm.Section{9n, VBP.elem_section_body(fns)}, Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)}, Dc.Wasm.Section{0n, VBP.name_section_body(names)}],
        VBP.decode_section_vec(1, U32.from_nat(6n+extra_arity), VBP.type_section_items(extra_arity), r3, hf1), s3)
      %ed : {Dc.Wasm.decode.sections(_, rest) ==
             Some{[
               Dc.Wasm.Section{1n, VBP.type_section_body(extra_arity)},
               Dc.Wasm.Section{3n, VBP.func_section_body(ts)},
               Dc.Wasm.Section{4n, VBP.table_section_body(ncl)},
               Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)},
               Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)},
               Dc.Wasm.Section{7n, VBP.export_section_body()},
               Dc.Wasm.Section{9n, VBP.elem_section_body(fns)},
               Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)},
               Dc.Wasm.Section{0n, VBP.name_section_body(names)}
             ]} : Maybe<&2, List<&2, Dc.Wasm.Section>>}
      %Equal.sym(List<&2, Word(8n)>, rest, List.append(&2, Word(8n), Em.Emit.section(1, VBP.type_section_body(extra_arity)), r3), erest) :
        {Dc.Wasm.decode.sections(9n+d, _) ==
         Some{[
           Dc.Wasm.Section{1n, VBP.type_section_body(extra_arity)},
           Dc.Wasm.Section{3n, VBP.func_section_body(ts)},
           Dc.Wasm.Section{4n, VBP.table_section_body(ncl)},
           Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)},
           Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)},
           Dc.Wasm.Section{7n, VBP.export_section_body()},
           Dc.Wasm.Section{9n, VBP.elem_section_body(fns)},
           Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, fs)},
           Dc.Wasm.Section{0n, VBP.name_section_body(names)}
         ]} : Maybe<&2, List<&2, Dc.Wasm.Section>>}
      s1

# PUBLIC THEOREM 6: Universal Wasm 3.0 binary decode for ANY `EmitTable.link_with_table` module!
def VBP.decode_link_with_table(
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +user_types: List<&2, U32>, closure_fns: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)) : Nat}
) -> {Dc.Wasm.decode.module(
        ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          closure_fns, Rt.Rt.bodies(entry_fn), units, names)) ==
      Some{VBP.linked_module_with_table(extra_arity, min_pages, entry_fn, closure_fns, user_types, user_funcs)}
        : Maybe<&2, Sx.Wasm.Module>}:
  match closure_fns:
    case Nil{}:
      VBP.decode_link(extra_arity, min_pages, entry_fn, user_types, user_funcs, units, names, hcodes, hlen, hok, hfit)
    case Con{+ch, +ct}:
      +fns = {Con{ch, ct} : List<&2, U32>}
      +ncl = Em.Emit.len(U32, fns)
      +ts = List.append(&2, U32, Rt.Rt.type_indices(), user_types)
      +all_bodies = List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), VBP.emit_funcs(user_funcs))
      +s0 = Em.Emit.name_section(names)
      +s10 = Em.Emit.section(10, VBP.code_section_body(entry_fn, user_funcs))
      +s9 = Em.Emit.section(9, VBP.elem_section_body(fns))
      +s7 = Em.Emit.export_section()
      +s6 = Em.Emit.global_section(min_pages)
      +s5 = Em.Emit.memory_section(min_pages)
      +s4_raw = Em.Emit.table_section(ncl)
      +s4 = Em.Emit.section(4, VBP.table_section_body(ncl))
      +s3 = Em.Emit.func_section(ts)
      +s1 = Em.Emit.type_section(3n+extra_arity)
      +r0 = List.append(&2, Word(8n), s0, Nil{})
      +r10 = List.append(&2, Word(8n), s10, r0)
      +r9 = List.append(&2, Word(8n), s9, r10)
      +r7 = List.append(&2, Word(8n), s7, r9)
      +r6 = List.append(&2, Word(8n), s6, r7)
      +r5 = List.append(&2, Word(8n), s5, r6)
      +r4_raw = List.append(&2, Word(8n), s4_raw, r5)
      +r3_raw = List.append(&2, Word(8n), s3, r4_raw)
      +rest_raw = List.append(&2, Word(8n), s1, r3_raw)
      +emod0: {ET.EmitTable.link_with_table(3n+extra_arity, min_pages, ts, fns, Rt.Rt.bodies(entry_fn), units, names) ==
               List.append(&2, Word(8n), Em.Emit.magic(), rest_raw) : List<&2, Word(8n)>} =
        Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>,
          uc => Em.Emit.concat([Em.Emit.magic(), s1, s3, s4_raw, s5, s6, s7, s9,
            Em.Emit.section(10, Em.Emit.vec(
              Em.Emit.len(List<&2, Word(8n)>, List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), uc)),
              Em.Emit.concat(List.append(&2, List<&2, Word(8n)>, Rt.Rt.bodies(entry_fn), uc)))), s0]),
          Em.Emit.unit_codes(units), VBP.emit_funcs(user_funcs), hcodes)
      +hfit_m0: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.magic(), rest_raw)))) ==
                 List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.magic(), rest_raw)) : Nat} =
        (%emod0 : {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), _))) == List.length(&2, Word(8n), _) : Nat}; hfit)
      +hfit_rest0 = VBP.u32_fit_app_r(Em.Emit.magic(), rest_raw, hfit_m0)
      +hfit_r3_0 = VBP.u32_fit_app_r(s1, r3_raw, hfit_rest0)
      +hfit_r4_0 = VBP.u32_fit_app_r(s3, r4_raw, hfit_r3_0)
      +hfit_r5_0 = VBP.u32_fit_app_r(s4_raw, r5, hfit_r4_0)
      +hfit_r6_0 = VBP.u32_fit_app_r(s5, r6, hfit_r5_0)
      +hfit_r7_0 = VBP.u32_fit_app_r(s6, r7, hfit_r6_0)
      +hfit_r9_0 = VBP.u32_fit_app_r(s7, r9, hfit_r7_0)
      +hfit_s9_0 = VBP.u32_fit_app_l(s9, r10, hfit_r9_0)
      +seg = Em.Emit.cat([Em.Emit.b(6), Em.Emit.b(0), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(99), Em.Emit.b(4)],
        Em.Emit.vec(ncl, ET.EmitTable.ref_func_exprs(fns)))
      +hfit_b9 = VBP.u32_fit_section_vec(9, 1, seg, hfit_s9_0)
      +rf = ET.EmitTable.ref_func_exprs(fns)
      +v = Em.Emit.vec(ncl, rf)
      +hle_ncl = VBP.nat_le_trans(List.length(&2, U32, fns), List.length(&2, Word(8n), v), List.length(&2, Word(8n), VBP.elem_section_body(fns)),
        VBP.nat_le_trans(List.length(&2, U32, fns), List.length(&2, Word(8n), rf), List.length(&2, Word(8n), v),
          VBP.len_ref_exprs_ge(fns), VBP.len_app_le_r(Word(8n), Em.Emit.uleb(ncl), rf)),
        VBP.len_app_le_r(Word(8n),
          [Em.Emit.b(1), Em.Emit.b(6), Em.Emit.b(0), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(99), Em.Emit.b(4)], v))
      +hfit_ncl = VBP.u32_fit_to_emit_len(U32, fns, VBP.u32_fit_le(List.length(&2, U32, fns), List.length(&2, Word(8n), VBP.elem_section_body(fns)), hle_ncl, hfit_b9))
      +hnz = VBP.u32_nonzero_of_succ(ncl, List.length(&2, U32, ct), hfit_ncl)
      +es4: {s4_raw == s4 : List<&2, Word(8n)>} =
        Equal.cong(Bool, List<&2, Word(8n)>, z => Em.Emit.table_section.if(z, ncl), U32.is_zero(ncl), False{}, hnz)
      +r4 = List.append(&2, Word(8n), s4, r5)
      +r3 = List.append(&2, Word(8n), s3, r4)
      +rest = List.append(&2, Word(8n), s1, r3)
      +emod: {ET.EmitTable.link_with_table(3n+extra_arity, min_pages, ts, fns, Rt.Rt.bodies(entry_fn), units, names) ==
              List.append(&2, Word(8n), Em.Emit.magic(), rest) : List<&2, Word(8n)>} =
        Equal.trans(List<&2, Word(8n)>,
          ET.EmitTable.link_with_table(3n+extra_arity, min_pages, ts, fns, Rt.Rt.bodies(entry_fn), units, names),
          List.append(&2, Word(8n), Em.Emit.magic(), rest_raw),
          List.append(&2, Word(8n), Em.Emit.magic(), rest),
          emod0,
          Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>,
            t => List.append(&2, Word(8n), Em.Emit.magic(), List.append(&2, Word(8n), s1, List.append(&2, Word(8n), s3, List.append(&2, Word(8n), t, r5)))),
            s4_raw, s4, es4))
      +hfit_m: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.magic(), rest)))) ==
                List.length(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.magic(), rest)) : Nat} =
        (%emod : {U32.to_nat(U32.from_nat(List.length(&2, Word(8n), _))) == List.length(&2, Word(8n), _) : Nat}; hfit)
      +hfit_rest = VBP.u32_fit_app_r(Em.Emit.magic(), rest, hfit_m)
      +hfit_s1 = VBP.u32_fit_app_l(s1, r3, hfit_rest)
      +hfit_r3 = VBP.u32_fit_app_r(s1, r3, hfit_rest)
      +hfit_s3 = VBP.u32_fit_app_l(s3, r4, hfit_r3)
      +hfit_r4 = VBP.u32_fit_app_r(s3, r4, hfit_r3)
      +hfit_s4 = VBP.u32_fit_app_l(s4, r5, hfit_r4)
      +hfit_r5 = VBP.u32_fit_app_r(s4, r5, hfit_r4)
      +hfit_s5 = VBP.u32_fit_app_l(s5, r6, hfit_r5)
      +hfit_r6 = VBP.u32_fit_app_r(s5, r6, hfit_r5)
      +hfit_s6 = VBP.u32_fit_app_l(s6, r7, hfit_r6)
      +hfit_r7 = VBP.u32_fit_app_r(s6, r7, hfit_r6)
      +hfit_r9 = VBP.u32_fit_app_r(s7, r9, hfit_r7)
      +hfit_r10 = VBP.u32_fit_app_r(s9, r10, hfit_r9)
      +hfit_s10 = VBP.u32_fit_app_l(s10, r0, hfit_r10)
      +hfit_r0 = VBP.u32_fit_app_r(s10, r0, hfit_r10)
      +hfit_s0 = VBP.u32_fit_app_l(s0, Nil{}, hfit_r0)
      +hfit_b1 = VBP.u32_fit_section_vec(1, U32.from_nat(6n+extra_arity), VBP.type_section_items(extra_arity), hfit_s1)
      +hfit_b3 = VBP.u32_fit_section_vec(3, Em.Emit.len(U32, ts), Em.Emit.concat(Em.Emit.map_uleb(ts)), hfit_s3)
      +hfit_b4 = VBP.u32_fit_section_vec(4, 1, Em.Emit.cat([Em.Emit.b(99), Em.Emit.b(4), Em.Emit.b(0)], Em.Emit.uleb(ncl)), hfit_s4)
      +hfit_b5 = VBP.u32_fit_section_vec(5, 1, Con{Em.Emit.b(0), Em.Emit.uleb(min_pages)}, hfit_s5)
      +g0 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(65536)), [Em.Emit.b(11)]))
      +g1 = Em.Emit.cat([Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66)], Em.Emit.cat(Em.Emit.sleb64(Em.Emit.u32_to_w64(U32.shln(min_pages, 16n))), [Em.Emit.b(11)]))
      +g2 = {[Em.Emit.b(126), Em.Emit.b(1), Em.Emit.b(66), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
      +g3 = {[Em.Emit.b(127), Em.Emit.b(1), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11)] : List<&2, Word(8n)>}
      +hfit_b6 = VBP.u32_fit_section_vec(6, 4, Em.Emit.cat(g0, Em.Emit.cat(g1, Em.Emit.cat(g2, g3))), hfit_s6)
      +hfit_b10 = VBP.u32_fit_section_vec(10, Em.Emit.len(List<&2, Word(8n)>, all_bodies), Em.Emit.concat(all_bodies), hfit_s10)
      +hf0 = VBP.u32_fit_section_cons(0, Em.Emit.b(4),
        Con{Em.Emit.b(110), Con{Em.Emit.b(97), Con{Em.Emit.b(109), Con{Em.Emit.b(101), VBP.name_section_sub1(names)}}}}, hfit_s0)
      +hle9 = VBP.nat_le_trans(9n, List.length(&2, Word(8n), s7), List.length(&2, Word(8n), rest),
        VBP.export_section_len_ge9(),
        VBP.nat_le_trans(List.length(&2, Word(8n), s7), List.length(&2, Word(8n), r7), List.length(&2, Word(8n), rest),
          VBP.len_app_le_l(Word(8n), s7, r9),
          VBP.nat_le_trans(List.length(&2, Word(8n), r7), List.length(&2, Word(8n), r6), List.length(&2, Word(8n), rest),
            VBP.len_app_le_r(Word(8n), s6, r7),
            VBP.nat_le_trans(List.length(&2, Word(8n), r6), List.length(&2, Word(8n), r5), List.length(&2, Word(8n), rest),
              VBP.len_app_le_r(Word(8n), s5, r6),
              VBP.nat_le_trans(List.length(&2, Word(8n), r5), List.length(&2, Word(8n), r4), List.length(&2, Word(8n), rest),
                VBP.len_app_le_r(Word(8n), s4, r5),
                VBP.nat_le_trans(List.length(&2, Word(8n), r4), List.length(&2, Word(8n), r3), List.length(&2, Word(8n), rest),
                  VBP.len_app_le_r(Word(8n), s3, r4),
                  VBP.len_app_le_r(Word(8n), s1, r3)))))))
      +esecs = VBP.decode_sections_9.of(List.length(&2, Word(8n), rest), extra_arity, min_pages, entry_fn, ts, ch, ct, user_funcs, names, rest, {==},
        VBP.nat_le_diff(9n, List.length(&2, Word(8n), rest), hle9),
        VBP.u32_fit_to_emit_len(Word(8n), VBP.type_section_body(extra_arity), hfit_b1),
        VBP.u32_fit_to_emit_len(Word(8n), VBP.func_section_body(ts), hfit_b3),
        VBP.u32_fit_to_emit_len(Word(8n), VBP.table_section_body(ncl), hfit_b4),
        VBP.u32_fit_to_emit_len(Word(8n), VBP.memory_section_body(min_pages), hfit_b5),
        VBP.u32_fit_to_emit_len(Word(8n), VBP.global_section_body(min_pages), hfit_b6),
        VBP.u32_fit_to_emit_len(Word(8n), VBP.elem_section_body(fns), hfit_b9),
        VBP.u32_fit_to_emit_len(Word(8n), VBP.code_section_body(entry_fn, user_funcs), hfit_b10),
        hf0)
      +mod = VBP.linked_module(extra_arity, min_pages, entry_fn, [VBP.closure_table(ncl)], [VBP.closure_elem(fns)], user_types, user_funcs)
      %Equal.sym(List<&2, Word(8n)>,
        ET.EmitTable.link_with_table(3n+extra_arity, min_pages, ts, fns, Rt.Rt.bodies(entry_fn), units, names),
        List.append(&2, Word(8n), Em.Emit.magic(), rest), emod) :
        {Dc.Wasm.decode.module(_) == Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Dc.Wasm.Section>>,
        Dc.Wasm.decode.sections(List.length(&2, Word(8n), rest), rest),
        Some{[
          Dc.Wasm.Section{1n, VBP.type_section_body(extra_arity)},
          Dc.Wasm.Section{3n, VBP.func_section_body(ts)},
          Dc.Wasm.Section{4n, VBP.table_section_body(ncl)},
          Dc.Wasm.Section{5n, VBP.memory_section_body(min_pages)},
          Dc.Wasm.Section{6n, VBP.global_section_body(min_pages)},
          Dc.Wasm.Section{7n, VBP.export_section_body()},
          Dc.Wasm.Section{9n, VBP.elem_section_body(fns)},
          Dc.Wasm.Section{10n, VBP.code_section_body(entry_fn, user_funcs)},
          Dc.Wasm.Section{0n, VBP.name_section_body(names)}
        ]}, esecs) :
        {Dc.Wasm.decode.module.sections(_) == Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Functype>>,
        Dc.Wasm.decode.part(~Sx.Wasm.Functype, ~(f => b => Dc.Wasm.decode.rectype(b)), Some{VBP.type_section_body(extra_arity)}),
        Some{VBP.linked_types(extra_arity)}, VBP.decode_type_section_part(extra_arity, hfit_b1)) :
        {Maybe.bind(&2, List<&2, Sx.Wasm.Functype>, Sx.Wasm.Module, _, ts0 =>
         Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{VBP.func_section_body(ts)}), idx =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Table>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Some{VBP.table_section_body(ncl)}), tabs =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{VBP.memory_section_body(min_pages)}), mems =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}), gs =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}), es =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{VBP.elem_section_body(fns)}), els =>
         Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
         Dc.Wasm.module.of(ts0, idx, tabs, mems, Nil{}, gs, es, None{}, els, None{}, cs, Nil{}))))))))) ==
         Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, U32>>,
        Dc.Wasm.decode.part(~U32, ~(f => b => Dc.Wasm.decode.u32(b)), Some{VBP.func_section_body(ts)}),
        Some{ts}, VBP.decode_func_section_part(ts, hfit_b3)) :
        {Maybe.bind(&2, List<&2, U32>, Sx.Wasm.Module, _, idx =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Table>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Some{VBP.table_section_body(ncl)}), tabs =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{VBP.memory_section_body(min_pages)}), mems =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}), gs =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}), es =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{VBP.elem_section_body(fns)}), els =>
         Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
         Dc.Wasm.module.of(VBP.linked_types(extra_arity), idx, tabs, mems, Nil{}, gs, es, None{}, els, None{}, cs, Nil{})))))))) ==
         Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Table>>,
        Dc.Wasm.decode.part(~Sx.Wasm.Table, ~Dc.Wasm.decode.table, Some{VBP.table_section_body(ncl)}),
        Some{[VBP.closure_table(ncl)]}, VBP.decode_table_section_part(ncl)) :
        {Maybe.bind(&2, List<&2, Sx.Wasm.Table>, Sx.Wasm.Module, _, tabs =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{VBP.memory_section_body(min_pages)}), mems =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}), gs =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}), es =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{VBP.elem_section_body(fns)}), els =>
         Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
         Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, tabs, mems, Nil{}, gs, es, None{}, els, None{}, cs, Nil{}))))))) ==
         Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Memtype>>,
        Dc.Wasm.decode.part(~Sx.Wasm.Memtype, ~(f => b => Dc.Wasm.decode.memtype(b)), Some{VBP.memory_section_body(min_pages)}),
        Some{[VBP.linked_mem(min_pages)]}, VBP.decode_memory_section_part(min_pages)) :
        {Maybe.bind(&2, List<&2, Sx.Wasm.Memtype>, Sx.Wasm.Module, _, mems =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}), gs =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}), es =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{VBP.elem_section_body(fns)}), els =>
         Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
         Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, [VBP.closure_table(ncl)], mems, Nil{}, gs, es, None{}, els, None{}, cs, Nil{})))))) ==
         Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Global>>,
        Dc.Wasm.decode.part(~Sx.Wasm.Global, ~Dc.Wasm.decode.global, Some{VBP.global_section_body(min_pages)}),
        Some{VBP.linked_globals(min_pages)}, VBP.decode_global_section_part(min_pages)) :
        {Maybe.bind(&2, List<&2, Sx.Wasm.Global>, Sx.Wasm.Module, _, gs =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}), es =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{VBP.elem_section_body(fns)}), els =>
         Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
         Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, [VBP.closure_table(ncl)], [VBP.linked_mem(min_pages)], Nil{}, gs, es, None{}, els, None{}, cs, Nil{}))))) ==
         Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Export>>,
        Dc.Wasm.decode.part(~Sx.Wasm.Export, ~(f => b => Dc.Wasm.decode.export(b)), Some{VBP.export_section_body()}),
        Some{VBP.linked_exports()}, VBP.decode_export_section_part()) :
        {Maybe.bind(&2, List<&2, Sx.Wasm.Export>, Sx.Wasm.Module, _, es =>
         Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{VBP.elem_section_body(fns)}), els =>
         Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
         Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, [VBP.closure_table(ncl)], [VBP.linked_mem(min_pages)], Nil{}, VBP.linked_globals(min_pages), es, None{}, els, None{}, cs, Nil{})))) ==
         Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Elem>>,
        Dc.Wasm.decode.part(~Sx.Wasm.Elem, ~Dc.Wasm.decode.elem, Some{VBP.elem_section_body(fns)}),
        Some{[VBP.closure_elem(fns)]}, VBP.decode_elem_section_part(ch, ct, hfit_b9)) :
        {Maybe.bind(&2, List<&2, Sx.Wasm.Elem>, Sx.Wasm.Module, _, els =>
         Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module,
           Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}), cs =>
         Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, [VBP.closure_table(ncl)], [VBP.linked_mem(min_pages)], Nil{}, VBP.linked_globals(min_pages), VBP.linked_exports(), None{}, els, None{}, cs, Nil{}))) ==
         Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Dc.Wasm.Code>>,
        Dc.Wasm.decode.part(~Dc.Wasm.Code, ~Dc.Wasm.decode.code, Some{VBP.code_section_body(entry_fn, user_funcs)}),
        Some{List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(user_funcs))},
        VBP.decode_code_section_part(entry_fn, user_funcs, hok, hfit_b10)) :
        {Maybe.bind(&2, List<&2, Dc.Wasm.Code>, Sx.Wasm.Module, _, cs =>
         Dc.Wasm.module.of(VBP.linked_types(extra_arity), ts, [VBP.closure_table(ncl)], [VBP.linked_mem(min_pages)], Nil{}, VBP.linked_globals(min_pages), VBP.linked_exports(), None{}, [VBP.closure_elem(fns)], None{}, cs, Nil{})) ==
         Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Maybe<&2, List<&2, Sx.Wasm.Func>>,
        Dc.Wasm.funcs.of(ts, List.append(&2, Dc.Wasm.Code, VBP.rt_codes(entry_fn), VBP.spec_user_codes(user_funcs))),
        Some{List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(user_types, user_funcs))},
        VBP.funcs_of_linked(entry_fn, user_types, user_funcs, hlen)) :
        {Maybe.bind(&2, List<&2, Sx.Wasm.Func>, Sx.Wasm.Module, _, +fs0 =>
           Dc.Wasm.keep(Sx.Wasm.Module, Dc.Wasm.datacount.is_ok(None{}, Nil{}, fs0),
             Sx.Wasm.Module{VBP.linked_types(extra_arity), fs0, [VBP.closure_table(ncl)], [VBP.linked_mem(min_pages)], VBP.linked_globals(min_pages), Nil{}, [VBP.closure_elem(fns)], Nil{}, None{}, VBP.linked_exports()})) ==
         Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      %Equal.sym(Bool,
        Dc.Wasm.funcs.has_data(List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(user_types, user_funcs))),
        False{}, VBP.linked_funcs_has_data_false(entry_fn, user_types, user_funcs)) :
        {Dc.Wasm.keep(Sx.Wasm.Module, Bool.not(_), mod) == Some{mod} : Maybe<&2, Sx.Wasm.Module>}
      {==}


# 4. Universal Linked Module Wasm 3.0 Validation & `in_subset` Proofs
# -------------------------------------------------------------------

def VBP.word_eq_sound(n: Nat, a: Word(n), b: Word(n),
  +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}
) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+ha, +ta} WCon{+hb, +tb}:
          +r = Word.cmp(p, ta, tb)
          +eh = RP.RP.cmp_fin_eq_bit(ha, hb, r, h)
          +et = VBP.word_eq_sound(p, ta, tb, RP.RP.cmp_fin_eq_rest(ha, hb, r, h))
          %Equal.sym(Bool, ha, hb, eh) : {WCon{_, ta} == WCon{hb, tb} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), w => WCon{hb, w}, ta, tb, et)

def VBP.u32_eq_sound(a: U32, b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, wa, wb, VBP.word_eq_sound(32n, wa, wb, h))

def VBP.word_cmp_pad(n: Nat, +m: Nat, a: Word(n), b: Word(n)) ->
  {Word.cmp(Nat.add(n, m), Sd.Word.pad(n, m, a), Sd.Word.pad(n, m, b)) == Word.cmp(n, a, b) : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          VBP.word_cmp_refl(m, Word.zero(m))
    case 1n+(+p):
      match a b:
        case WCon{ha, ta} WCon{hb, tb}:
          Equal.cong(Cmp, Cmp, r => Word.cmp.fin(ha, hb, r),
            Word.cmp(Nat.add(p, m), Sd.Word.pad(p, m, ta), Sd.Word.pad(p, m, tb)),
            Word.cmp(p, ta, tb), VBP.word_cmp_pad(p, m, ta, tb))

def VBP.cmp_fin_le_t(a: Bool, c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(a, True{}, c)) == True{} : Bool}:
  match a c:
    case _ LT{}: {==}
    case True{} EQ{}: {==}
    case False{} EQ{}: {==}
    case _ GT{}: VBP.ft({Cmp.is_le(Word.cmp.fin(a, True{}, GT{})) == True{} : Bool}, h)

def VBP.word_cmp_ones_le(n: Nat, w: Word(n)) ->
  {Cmp.is_le(Word.cmp(n, w, Sd.Word.fill(n, True{}))) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{a, +t}:
          VBP.cmp_fin_le_t(a, Word.cmp(p, t, Sd.Word.fill(p, True{})), VBP.word_cmp_ones_le(p, t))

def VBP.table_limit_ok(n: U32) ->
  {Vd.Wasm.valid.is_le64(Em.Emit.u32_to_w64(n), Word.sub(64n, Vd.Wasm.valid.bit(64n, 32n), Vd.Wasm.valid.bit(64n, 0n))) == True{} : Bool}:
  match n:
    case U32{+w}:
      %Equal.sym(Cmp,
        Word.cmp(64n, Sd.Word.pad(32n, 32n, w), Sd.Word.pad(32n, 32n, Sd.Word.fill(32n, True{}))),
        Word.cmp(32n, w, Sd.Word.fill(32n, True{})),
        VBP.word_cmp_pad(32n, 32n, w, Sd.Word.fill(32n, True{}))) :
        {Cmp.is_le(_) == True{} : Bool}
      VBP.word_cmp_ones_le(32n, w)

def VBP.valid_is_mems(min_pages: U32, hmem: {U32.is_le(min_pages, 65536) == True{} : Bool}) ->
  {Vd.Wasm.valid.is_mems([VBP.linked_mem(min_pages)]) == True{} : Bool}:
  match min_pages:
    case U32{+w}:
      %Equal.sym(Cmp,
        Word.cmp(64n, Sd.Word.pad(32n, 32n, w), Sd.Word.pad(32n, 32n, RP.RP.u32_word(65536))),
        Word.cmp(32n, w, RP.RP.u32_word(65536)),
        VBP.word_cmp_pad(32n, 32n, w, RP.RP.u32_word(65536))) :
        {Cmp.is_le(_) && True{} == True{} : Bool}
      %Equal.sym(Bool, Cmp.is_le(Word.cmp(32n, w, RP.RP.u32_word(65536))), True{}, hmem) :
        {_ && True{} == True{} : Bool}
      {==}

def VBP.is_vals_ok_repeat_i64(+n: U32, k: Nat) ->
  {Vd.Wasm.valid.is_vals_ok(n, EMP.EMP.repeat_i64(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      VBP.is_vals_ok_repeat_i64(n, p)

def VBP.valid_is_bir_types(k: Nat, +cur: Nat, +i: U32) ->
  {Vd.Wasm.valid.is_types(VBP.spec_bir_types(k, cur), i) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+m:
      +n = U32.inc(i)
      %Equal.sym(Bool, Vd.Wasm.valid.is_vals_ok(n, EMP.EMP.repeat_i64(cur)), True{},
        VBP.is_vals_ok_repeat_i64(n, cur)) :
        {(_ && True{}) && Vd.Wasm.valid.is_types(VBP.spec_bir_types(m, 1n+cur), n) == True{} : Bool}
      VBP.valid_is_bir_types(m, 1n+cur, n)

def VBP.valid_is_types(extra_arity: Nat) ->
  {Vd.Wasm.valid.is_types(VBP.linked_types(extra_arity), 0) == True{} : Bool}:
  VBP.valid_is_bir_types(extra_arity, 4n, 6)

def VBP.valid_is_globals(min_pages: U32, c: Vd.Wasm.Ctx) ->
  {Vd.Wasm.valid.is_globals(VBP.linked_globals(min_pages), c, []) == True{} : Bool}:
  match c:
    case Vd.Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def VBP.len_spec_bir_types(k: Nat, +cur: Nat) ->
  {List.length(&2, Sx.Wasm.Functype, VBP.spec_bir_types(k, cur)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+m:
      Equal.cong(Nat, Nat, x => 1n+x,
        List.length(&2, Sx.Wasm.Functype, VBP.spec_bir_types(m, 1n+cur)), m,
        VBP.len_spec_bir_types(m, 1n+cur))

def VBP.len_linked_types(extra_arity: Nat) ->
  {List.length(&2, Sx.Wasm.Functype, VBP.linked_types(extra_arity)) == 6n+extra_arity : Nat}:
  Equal.cong(Nat, Nat, x => 6n+x,
    List.length(&2, Sx.Wasm.Functype, VBP.spec_bir_types(extra_arity, 4n)), extra_arity,
    VBP.len_spec_bir_types(extra_arity, 4n))

def VBP.ZeroOrLt.of(z: Bool, n: Nat, w: Word(n)) -> Data:
  match z:
    case True{}:
      {w == Word.zero(n) : Word(n)}
    case False{}:
      {Word.cmp(n, Word.zero(n), w) == LT{} : Cmp}

def VBP.ZeroOrLt(+n: Nat, +w: Word(n)) -> Type:
  Sigma<Bool, z => VBP.ZeroOrLt.of(z, n, w)>

def VBP.word_zero_or_lt.step(+p: Nat, +t: Word(p), r: VBP.ZeroOrLt(p, t), h: Bool) ->
  VBP.ZeroOrLt(1n+p, WCon{h, t}):
  match r:
    case Tuple{False{}, elt}:
      Tuple{False{},
        (%Equal.sym(Cmp, Word.cmp(p, Word.zero(p), t), LT{}, elt) :
           {Word.cmp.fin(False{}, h, _) == LT{} : Cmp}; {==})}
    case Tuple{True{}, ez}:
      match h:
        case False{}:
          Tuple{True{}, Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, t, Word.zero(p), ez)}
        case True{}:
          Tuple{False{},
            (%Equal.sym(Word(p), t, Word.zero(p), ez) : {Word.cmp.fin(False{}, True{}, Word.cmp(p, Word.zero(p), _)) == LT{} : Cmp};
             %Equal.sym(Cmp, Word.cmp(p, Word.zero(p), Word.zero(p)), EQ{}, VBP.word_cmp_refl(p, Word.zero(p))) :
               {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp};
             {==})}

def VBP.word_zero_or_lt(n: Nat, w: Word(n)) -> VBP.ZeroOrLt(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Tuple{True{}, {==}}
    case 1n+(+p):
      match w:
        case WCon{h, +t}:
          VBP.word_zero_or_lt.step(p, t, VBP.word_zero_or_lt(p, t), h)

def VBP.u32_gt4.zero(
  +extra_arity: Nat, b0: Bool, b1: Bool, b2: Bool,
  h2: {Word.to_nat(32n, WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}) == 6n+extra_arity : Nat}
) -> {Cmp.is_lt(Word.cmp(32n, RP.RP.u32_word(4), WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}})) == True{} : Bool}:
  match b0 b1 b2:
    case True{} False{} True{}: {==}
    case False{} True{} True{}: {==}
    case True{} True{} True{}: {==}
    case False{} False{} False{}:
      VBP.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_le(6n, 6n+extra_arity), True{},
        Equal.cong(Nat, Bool, x => Nat.is_le(6n, x), 0n, 6n+extra_arity, h2), VBP.nat_le_zero(extra_arity)))
    case True{} False{} False{}:
      VBP.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_le(6n, 6n+extra_arity), True{},
        Equal.cong(Nat, Bool, x => Nat.is_le(6n, x), 1n, 6n+extra_arity, h2), VBP.nat_le_zero(extra_arity)))
    case False{} True{} False{}:
      VBP.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_le(6n, 6n+extra_arity), True{},
        Equal.cong(Nat, Bool, x => Nat.is_le(6n, x), 2n, 6n+extra_arity, h2), VBP.nat_le_zero(extra_arity)))
    case True{} True{} False{}:
      VBP.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_le(6n, 6n+extra_arity), True{},
        Equal.cong(Nat, Bool, x => Nat.is_le(6n, x), 3n, 6n+extra_arity, h2), VBP.nat_le_zero(extra_arity)))
    case False{} False{} True{}:
      VBP.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_le(6n, 6n+extra_arity), True{},
        Equal.cong(Nat, Bool, x => Nat.is_le(6n, x), 4n, 6n+extra_arity, h2), VBP.nat_le_zero(extra_arity)))

def VBP.u32_gt4.of(
  +extra_arity: Nat, +b0: Bool, +b1: Bool, +b2: Bool, +hi: Word(29n),
  r: VBP.ZeroOrLt(29n, hi),
  hfit: {Word.to_nat(32n, WCon{b0, WCon{b1, WCon{b2, hi}}}) == 6n+extra_arity : Nat}
) -> {Cmp.is_lt(Word.cmp(32n, RP.RP.u32_word(4), WCon{b0, WCon{b1, WCon{b2, hi}}})) == True{} : Bool}:
  match r:
    case Tuple{False{}, elt}:
      %Equal.sym(Cmp, Word.cmp(29n, Word.zero(29n), hi), LT{}, elt) :
        {Cmp.is_lt(Word.cmp.fin(False{}, b0, Word.cmp.fin(False{}, b1, Word.cmp.fin(True{}, b2, _)))) == True{} : Bool}
      {==}
    case Tuple{True{}, +ez}:
      %Equal.sym(Word(29n), hi, Word.zero(29n), ez) :
        {Cmp.is_lt(Word.cmp(32n, RP.RP.u32_word(4), WCon{b0, WCon{b1, WCon{b2, _}}})) == True{} : Bool}
      +h2: {Word.to_nat(32n, WCon{b0, WCon{b1, WCon{b2, Word.zero(29n)}}}) == 6n+extra_arity : Nat} =
        (%ez : {Word.to_nat(32n, WCon{b0, WCon{b1, WCon{b2, _}}}) == 6n+extra_arity : Nat}; hfit)
      VBP.u32_gt4.zero(extra_arity, b0, b1, b2, h2)

def VBP.u32_gt4(+extra_arity: Nat, u: U32, hfit: {U32.to_nat(u) == 6n+extra_arity : Nat}) ->
  {U32.is_lt(4, u) == True{} : Bool}:
  match u:
    case U32{WCon{b0, WCon{b1, WCon{b2, +hi}}}}:
      VBP.u32_gt4.of(extra_arity, b0, b1, b2, hi, VBP.word_zero_or_lt(29n, hi), hfit)

def VBP.ntypes_gt4(+extra_arity: Nat,
  hfit: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat}
) -> {U32.is_lt(4, Vd.Wasm.valid.count(Sx.Wasm.Functype, VBP.linked_types(extra_arity))) == True{} : Bool}:
  +e = Equal.cong(Nat, U32, x => U32.from_nat(x),
    List.length(&2, Sx.Wasm.Functype, VBP.linked_types(extra_arity)), 6n+extra_arity,
    VBP.len_linked_types(extra_arity))
  %Equal.sym(U32, U32.from_nat(List.length(&2, Sx.Wasm.Functype, VBP.linked_types(extra_arity))),
    U32.from_nat(6n+extra_arity), e) :
    {U32.is_lt(4, _) == True{} : Bool}
  VBP.u32_gt4(extra_arity, U32.from_nat(6n+extra_arity), hfit)

# Canon prefix & reflexivity at type index 4 (zero unfolding of extra_arity!)
def VBP.canon_prefix.step(
  +acc: List<&2, U32>, +x: U32, +res: List<&2, U32>,
  r: Sigma<List<&2, U32>, tail => {res == List.append(&2, U32, List.append(&2, U32, acc, [x]), tail) : List<&2, U32>}>
) -> Sigma<List<&2, U32>, tail => {res == List.append(&2, U32, acc, tail) : List<&2, U32>}>:
  match r:
    case Tuple{+tail, e}:
      Tuple{Con{x, tail}, Equal.trans(List<&2, U32>, res,
        List.append(&2, U32, List.append(&2, U32, acc, [x]), tail),
        List.append(&2, U32, acc, Con{x, tail}),
        e, WEP.WEP.app_assoc(U32, acc, [x], tail))}

def VBP.canon_prefix(
  ts: List<&2, Sx.Wasm.Functype>, +all: List<&2, Sx.Wasm.Functype>, +acc: List<&2, U32>, +i: U32
) -> Sigma<List<&2, U32>, tail => {Vd.Wasm.valid.canon(ts, all, acc, i) == List.append(&2, U32, acc, tail) : List<&2, U32>}>:
  match ts:
    case Nil{}:
      Tuple{Nil{}, Equal.sym(List<&2, U32>, List.append(&2, U32, acc, Nil{}), acc, WEP.WEP.app_nil(U32, acc))}
    case Con{t, +rest}:
      +x = Vd.Wasm.valid.canon.of(all, acc, i, t, 0)
      VBP.canon_prefix.step(acc, x,
        Vd.Wasm.valid.canon(rest, all, List.append(&2, U32, acc, [x]), U32.inc(i)),
        VBP.canon_prefix(rest, all, List.append(&2, U32, acc, [x]), U32.inc(i)))

def VBP.is_same_4_4.of(
  +cn: List<&2, U32>, +c0: U32, +c1: U32, +c2: U32, +c3: U32, +c4: U32,
  r: Sigma<List<&2, U32>, tail => {cn == List.append(&2, U32, [c0, c1, c2, c3, c4], tail) : List<&2, U32>}>
) -> {Vd.Wasm.valid.is_same(cn, 4, 4) == True{} : Bool}:
  match r:
    case Tuple{tail, e}:
      %Equal.sym(List<&2, U32>, cn, Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, tail}}}}}, e) :
        {Vd.Wasm.valid.is_same(_, 4, 4) == True{} : Bool}
      VBP.u32_eq_refl(c4)

def VBP.is_same_4_4(+extra_arity: Nat) ->
  {Vd.Wasm.valid.is_same(
     Vd.Wasm.valid.canon(VBP.linked_types(extra_arity), VBP.linked_types(extra_arity), [], 0), 4, 4) == True{} : Bool}:
  +all = VBP.linked_types(extra_arity)
  +c0 = Vd.Wasm.valid.canon.of(all, [], 0, RP.RP.ft_i32_1(), 0)
  +a1 = {[c0] : List<&2, U32>}
  +c1 = Vd.Wasm.valid.canon.of(all, a1, 1, RP.RP.ft_i32_2(), 0)
  +a2 = {[c0, c1] : List<&2, U32>}
  +c2 = Vd.Wasm.valid.canon.of(all, a2, 2, RP.RP.ft_i64_0(), 0)
  +a3 = {[c0, c1, c2] : List<&2, U32>}
  +c3 = Vd.Wasm.valid.canon.of(all, a3, 3, RP.RP.ft_i64_1(), 0)
  +a4 = {[c0, c1, c2, c3] : List<&2, U32>}
  +c4 = Vd.Wasm.valid.canon.of(all, a4, 4, RP.RP.ft_i64_2(), 0)
  +a5 = {[c0, c1, c2, c3, c4] : List<&2, U32>}
  VBP.is_same_4_4.of(Vd.Wasm.valid.canon(all, all, [], 0), c0, c1, c2, c3, c4,
    VBP.canon_prefix(Con{RP.RP.ft_i64_3(), VBP.spec_bir_types(extra_arity, 4n)}, all, a5, 5))

# Table & Elem validation helpers
def VBP.valid_is_tables_closure(
  +extra_arity: Nat, +ncl: U32, +fs: List<&2, U32>, +mems: List<&2, Sx.Wasm.Memtype>,
  +el: List<&2, Sx.Wasm.Valtype>, +rf: List<&2, U32>,
  +hnt: {U32.is_lt(4, Vd.Wasm.valid.count(Sx.Wasm.Functype, VBP.linked_types(extra_arity))) == True{} : Bool}
) -> {Vd.Wasm.valid.is_tables([VBP.closure_table(ncl)],
        Vd.Wasm.Ctx{VBP.linked_types(extra_arity),
          Vd.Wasm.valid.canon(VBP.linked_types(extra_arity), VBP.linked_types(extra_arity), [], 0),
          fs, Vd.Wasm.valid.tables([VBP.closure_table(ncl)]),
          mems, [], [], el, 0, rf, [], []}) == True{} : Bool}:
  +ts = VBP.linked_types(extra_arity)
  +cn = Vd.Wasm.valid.canon(ts, ts, [], 0)
  +tbs = Vd.Wasm.valid.tables([VBP.closure_table(ncl)])
  %Equal.sym(Bool, Vd.Wasm.valid.is_le64(Em.Emit.u32_to_w64(ncl), Word.sub(64n, Vd.Wasm.valid.bit(64n, 32n), Vd.Wasm.valid.bit(64n, 0n))), True{},
    VBP.table_limit_ok(ncl)) :
    {(_ && U32.is_lt(4, Vd.Wasm.valid.count(Sx.Wasm.Functype, ts))) &&
      (True{} && Vd.Wasm.valid.is_end(
        Vd.Wasm.Ctx{ts, cn, fs, tbs, mems, [], [], el, 0, rf, [], []},
        Vd.Wasm.valid.go([Sx.Wasm.Instr.ref_null{Sx.Wasm.Heaptype.idx{4}}],
          Vd.Wasm.Ctx{ts, cn, fs, tbs, mems, [], [], el, 0, rf, [], []},
          Vd.Wasm.Stack{[], False{}, []}),
        [Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}])) && True{} == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(4, Vd.Wasm.valid.count(Sx.Wasm.Functype, ts)), True{}, hnt) :
    {_ && (True{} && Vd.Wasm.valid.is_end(
        Vd.Wasm.Ctx{ts, cn, fs, tbs, mems, [], [], el, 0, rf, [], []},
        Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
          Vd.Wasm.valid.apply(
            Vd.Wasm.Ctx{ts, cn, fs, tbs, mems, [], [], el, 0, rf, [], []},
            Vd.Wasm.valid.when(Sx.Wasm.Functype, _, Sx.Wasm.Functype{[], [Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}]}),
            Vd.Wasm.Stack{[], False{}, []}),
          e => Some{e}),
        [Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}])) && True{} == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_same(cn, 4, 4), True{}, VBP.is_same_4_4(extra_arity)) :
    {Vd.Wasm.valid.is_empty(Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
      Vd.Wasm.valid.when(Vd.Wasm.Stack, _, Vd.Wasm.Stack{[], False{}, []}), e => Some{e})) && True{} == True{} : Bool}
  {==}

def VBP.is_some_u32_4(m: Maybe<&2, U32>) -> Bool:
  match m:
    case Some{x}: U32.is_eq(x, 4)
    case None{}: False{}

def VBP.some_u32_4_eq(m: Maybe<&2, U32>, h: {VBP.is_some_u32_4(m) == True{} : Bool}) ->
  {m == Some{4} : Maybe<&2, U32>}:
  match m:
    case None{}:
      VBP.ft({None{} == Some{4} : Maybe<&2, U32>}, h)
    case Some{x}:
      Equal.cong(U32, Maybe<&2, U32>, u => Some{u}, x, 4, VBP.u32_eq_sound(x, 4, h))

def VBP.closures_typed_4(+fs: List<&2, U32>, fns: List<&2, U32>) -> Bool:
  match fns:
    case Nil{}:
      True{}
    case Con{fn_idx, rest}:
      VBP.is_some_u32_4(Vd.Wasm.at(U32, fs, fn_idx)) && VBP.closures_typed_4(fs, rest)

def VBP.refs_of_ref_exprs(fns: List<&2, U32>, +tail: List<&2, U32>) ->
  {Vd.Wasm.valid.refs.exprs(ETP.ETP.spec_ref_exprs(fns), tail) == List.append(&2, U32, fns, tail) : List<&2, U32>}:
  match fns:
    case Nil{}:
      {==}
    case Con{fn_idx, rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{fn_idx, r},
        Vd.Wasm.valid.refs.exprs(ETP.ETP.spec_ref_exprs(rest), tail),
        List.append(&2, U32, rest, tail),
        VBP.refs_of_ref_exprs(rest, tail))

def VBP.list_any_if_true(f: Unit -> Bool, b: Bool, hf: {f(Unit{}) == True{} : Bool}) ->
  {List.any.if(f, b) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: hf

def VBP.contains_u32_mid(pre: List<&2, U32>, +x: U32, +post: List<&2, U32>) ->
  {List.contains(~U32, ~U32.is_eq, List.append(&2, U32, pre, Con{x, post}), x) == True{} : Bool}:
  match pre:
    case Nil{}:
      %Equal.sym(Bool, U32.is_eq(x, x), True{}, VBP.u32_eq_refl(x)) :
        {List.any.if(u => List.contains(~U32, ~U32.is_eq, post, x), _) == True{} : Bool}
      {==}
    case Con{+h, +t}:
      VBP.list_any_if_true(u => List.contains(~U32, ~U32.is_eq, List.append(&2, U32, t, Con{x, post}), x),
        U32.is_eq(h, x), VBP.contains_u32_mid(t, x, post))

def VBP.valid_ref_exprs_go(
  fns: List<&2, U32>, +c: Vd.Wasm.Ctx, +pre: List<&2, U32>, +post: List<&2, U32>,
  +hrefs: {Vd.Wasm.Ctx.refs(c) == List.append(&2, U32, pre, List.append(&2, U32, fns, post)) : List<&2, U32>},
  +hsame: {Vd.Wasm.valid.is_same(Vd.Wasm.Ctx.canon(c), 4, 4) == True{} : Bool},
  +ht4: {VBP.closures_typed_4(Vd.Wasm.Ctx.funcs(c), fns) == True{} : Bool}
) -> {Vd.Wasm.valid.is_exprs(ETP.ETP.spec_ref_exprs(fns), c, Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}) == True{} : Bool}:
  match fns:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hx4 = VBP.some_u32_4_eq(Vd.Wasm.at(U32, Vd.Wasm.Ctx.funcs(c), x),
        VBP.and_l(VBP.is_some_u32_4(Vd.Wasm.at(U32, Vd.Wasm.Ctx.funcs(c), x)), VBP.closures_typed_4(Vd.Wasm.Ctx.funcs(c), rest), ht4))
      +hrest_t4 = VBP.and_r(VBP.is_some_u32_4(Vd.Wasm.at(U32, Vd.Wasm.Ctx.funcs(c), x)), VBP.closures_typed_4(Vd.Wasm.Ctx.funcs(c), rest), ht4)
      +hin: {List.contains(~U32, ~U32.is_eq, Vd.Wasm.Ctx.refs(c), x) == True{} : Bool} =
        (%Equal.sym(List<&2, U32>, Vd.Wasm.Ctx.refs(c), List.append(&2, U32, pre, Con{x, List.append(&2, U32, rest, post)}), hrefs) :
           {List.contains(~U32, ~U32.is_eq, _, x) == True{} : Bool};
         VBP.contains_u32_mid(pre, x, List.append(&2, U32, rest, post)))
      +hrefs_next: {Vd.Wasm.Ctx.refs(c) == List.append(&2, U32, List.append(&2, U32, pre, [x]), List.append(&2, U32, rest, post)) : List<&2, U32>} =
        Equal.trans(List<&2, U32>, Vd.Wasm.Ctx.refs(c),
          List.append(&2, U32, pre, Con{x, List.append(&2, U32, rest, post)}),
          List.append(&2, U32, List.append(&2, U32, pre, [x]), List.append(&2, U32, rest, post)),
          hrefs,
          Equal.sym(List<&2, U32>,
            List.append(&2, U32, List.append(&2, U32, pre, [x]), List.append(&2, U32, rest, post)),
            List.append(&2, U32, pre, Con{x, List.append(&2, U32, rest, post)}),
            WEP.WEP.app_assoc(U32, pre, [x], List.append(&2, U32, rest, post))))
      +h1: {Vd.Wasm.valid.is_expr(c, [Sx.Wasm.Instr.ref_func{x}], Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}) == True{} : Bool} =
        (%Equal.sym(Bool, List.contains(~U32, ~U32.is_eq, Vd.Wasm.Ctx.refs(c), x), True{}, hin) :
           {True{} && Vd.Wasm.valid.is_end(c,
              Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
                Vd.Wasm.valid.apply(c, Vd.Wasm.valid.ref_func.of(_, Vd.Wasm.at(U32, Vd.Wasm.Ctx.funcs(c), x)), Vd.Wasm.Stack{[], False{}, []}),
                e => Some{e}),
              [Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}]) == True{} : Bool};
         %Equal.sym(Maybe<&2, U32>, Vd.Wasm.at(U32, Vd.Wasm.Ctx.funcs(c), x), Some{4}, hx4) :
           {Vd.Wasm.valid.is_end(c,
              Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
                Vd.Wasm.valid.apply(c, Vd.Wasm.valid.ref_func.of(True{}, _), Vd.Wasm.Stack{[], False{}, []}),
                e => Some{e}),
              [Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}]) == True{} : Bool};
         %Equal.sym(Bool, Vd.Wasm.valid.is_same(Vd.Wasm.Ctx.canon(c), 4, 4), True{}, hsame) :
           {Vd.Wasm.valid.is_empty(Maybe.bind(&2, Vd.Wasm.Stack, Vd.Wasm.Stack,
              Vd.Wasm.valid.when(Vd.Wasm.Stack, _, Vd.Wasm.Stack{[], False{}, []}), e => Some{e})) == True{} : Bool};
         {==})
      VBP.and_intro(
        Vd.Wasm.valid.is_expr(c, [Sx.Wasm.Instr.ref_func{x}], Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}),
        Vd.Wasm.valid.is_exprs(ETP.ETP.spec_ref_exprs(rest), c, Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}),
        h1, VBP.valid_ref_exprs_go(rest, c, List.append(&2, U32, pre, [x]), post, hrefs_next, hsame, hrest_t4))

def VBP.valid_is_elems_closure(
  +extra_arity: Nat, +ncl: U32, +fns: List<&2, U32>, +fs: List<&2, U32>, +mems: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>,
  +hnt: {U32.is_lt(4, Vd.Wasm.valid.count(Sx.Wasm.Functype, VBP.linked_types(extra_arity))) == True{} : Bool},
  +ht4: {VBP.closures_typed_4(fs, fns) == True{} : Bool}
) -> {Vd.Wasm.valid.is_elems([VBP.closure_elem(fns)],
        Vd.Wasm.Ctx{VBP.linked_types(extra_arity),
          Vd.Wasm.valid.canon(VBP.linked_types(extra_arity), VBP.linked_types(extra_arity), [], 0),
          fs, Vd.Wasm.valid.tables([VBP.closure_table(ncl)]),
          mems, gs, [], Vd.Wasm.valid.elems([VBP.closure_elem(fns)]), 0,
          Vd.Wasm.valid.refs.exprs(ETP.ETP.spec_ref_exprs(fns), [0, 1]), [], []}) == True{} : Bool}:
  +ts = VBP.linked_types(extra_arity)
  +cn = Vd.Wasm.valid.canon(ts, ts, [], 0)
  +c: Vd.Wasm.Ctx = Vd.Wasm.Ctx{ts, cn, fs,
    Vd.Wasm.valid.tables([VBP.closure_table(ncl)]),
    mems, gs, [], Vd.Wasm.valid.elems([VBP.closure_elem(fns)]), 0,
    Vd.Wasm.valid.refs.exprs(ETP.ETP.spec_ref_exprs(fns), [0, 1]), [], []}
  +hsame = VBP.is_same_4_4(extra_arity)
  +hes = VBP.valid_ref_exprs_go(fns, c, [], [0, 1], VBP.refs_of_ref_exprs(fns, [0, 1]), hsame, ht4)
  %Equal.sym(Bool, U32.is_lt(4, Vd.Wasm.valid.count(Sx.Wasm.Functype, ts)), True{}, hnt) :
    {_ && Vd.Wasm.valid.is_exprs(ETP.ETP.spec_ref_exprs(fns), c, Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}) &&
      (Vd.Wasm.valid.is_same(cn, 4, 4) && True{}) && True{} == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_exprs(ETP.ETP.spec_ref_exprs(fns), c, Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{4}}), True{}, hes) :
    {_ && (Vd.Wasm.valid.is_same(cn, 4, 4) && True{}) && True{} == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_same(cn, 4, 4), True{}, hsame) :
    {(_ && True{}) && True{} == True{} : Bool}
  {==}

# --- Functions Validation (8 RP.valid_* + arbitrary user Bir.Funcs via VBP.valid_func) ---

def VBP.valid_funcs_user(
  ts: List<&2, U32>, fs: List<&2, Ir.Bir.Func>,
  hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool}
) -> {Vd.Wasm.valid.funcs(VBP.user_funcs_of(ts, fs)) == ts : List<&2, U32>}:
  match ts fs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      VBP.ft({Nil{} == Nil{} : List<&2, U32>}, hlen)
    case Con{ty, tr} Nil{}:
      VBP.ft({Nil{} == Con{ty, tr} : List<&2, U32>}, hlen)
    case Con{ty, tr} Con{Ir.Bir.Func{_, _, _, _}, fr}:
      Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{ty, r},
        Vd.Wasm.valid.funcs(VBP.user_funcs_of(tr, fr)), tr, VBP.valid_funcs_user(tr, fr, hlen))

def VBP.valid_funcs_linked(
  +entry_fn: U32, +ts: List<&2, U32>, +fs: List<&2, Ir.Bir.Func>,
  hlen: {Nat.is_eq(List.length(&2, U32, ts), List.length(&2, Ir.Bir.Func, fs)) == True{} : Bool}
) -> {Vd.Wasm.valid.funcs(List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(ts, fs))) ==
      List.append(&2, U32, Rt.Rt.type_indices(), ts) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, r => List.append(&2, U32, Rt.Rt.type_indices(), r),
    Vd.Wasm.valid.funcs(VBP.user_funcs_of(ts, fs)), ts, VBP.valid_funcs_user(ts, fs, hlen))

def VBP.user_funcs_wf(+c: Vd.Wasm.Ctx, ts: List<&2, U32>, fs: List<&2, Ir.Bir.Func>) -> Bool:
  match ts fs:
    case Nil{} Nil{}:
      True{}
    case Con{ty, tr} Con{+f, fr}:
      VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), VBP.func_params(f)) &&
      (VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.i64()]), VBP.func_locs(f), VBP.func_body(f)) &&
       VBP.user_funcs_wf(c, tr, fr))
    case _ _:
      False{}

def VBP.valid_user_funcs(
  +c: Vd.Wasm.Ctx, ts: List<&2, U32>, fs: List<&2, Ir.Bir.Func>,
  +hctx: {VBP.is_bir_ctx(Vd.Wasm.Ctx.func(c, [VBP.i64()])) == True{} : Bool},
  +hwf: {VBP.user_funcs_wf(c, ts, fs) == True{} : Bool}
) -> {Vd.Wasm.valid.is_funcs(VBP.user_funcs_of(ts, fs), c) == True{} : Bool}:
  match ts fs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      VBP.ft({True{} == True{} : Bool}, hwf)
    case Con{_, _} Nil{}:
      VBP.ft({True{} == True{} : Bool}, hwf)
    case Con{+ty, +tr} Con{Ir.Bir.Func{+params, +locals, +body, +origin}, +fr}:
      +f: Ir.Bir.Func = Ir.Bir.Func{params, locals, body, origin}
      +hft = VBP.ft_i64_eq(Vd.Wasm.valid.functype(c, ty), params,
        VBP.and_l(VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), params),
          VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.i64()]), VBP.func_locs(f), body) && VBP.user_funcs_wf(c, tr, fr), hwf))
      +hr = VBP.and_r(VBP.is_ft_i64(Vd.Wasm.valid.functype(c, ty), params),
        VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.i64()]), VBP.func_locs(f), body) && VBP.user_funcs_wf(c, tr, fr), hwf)
      +hbody = VBP.and_l(VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.i64()]), VBP.func_locs(f), body),
        VBP.user_funcs_wf(c, tr, fr), hr)
      +htl = VBP.and_r(VBP.stmt_wf(Vd.Wasm.Ctx.func(c, [VBP.i64()]), VBP.func_locs(f), body),
        VBP.user_funcs_wf(c, tr, fr), hr)
      VBP.and_intro(
        Vd.Wasm.valid.is_func.of(c, Vd.Wasm.valid.functype(c, ty), WEP.WEP.spec_locals(locals),
          WEP.WEP.ic(WEP.WEP.spec_stmt(body), [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{Word.zero(64n)}}])),
        Vd.Wasm.valid.is_funcs(VBP.user_funcs_of(tr, fr), c),
        VBP.valid_func(c, ty, f, hctx, hft, hbody),
        VBP.valid_user_funcs(c, tr, fr, hctx, htl))

def VBP.linked_ctx(
  +extra_arity: Nat, min_pages: U32,
  +tables: List<&2, Sx.Wasm.Table>, +elems: List<&2, Sx.Wasm.Elem>,
  user_types: List<&2, U32>
) -> Vd.Wasm.Ctx:
  +ts = VBP.linked_types(extra_arity)
  +refs = Vd.Wasm.valid.refs.tables(tables, Vd.Wasm.valid.refs.elems(elems, [0, 1]))
  RP.RP.ctx(VBP.spec_bir_types(extra_arity, 4n), Vd.Wasm.valid.canon(ts, ts, [], 0),
    user_types, Vd.Wasm.valid.tables(tables), Sx.Wasm.Limits{Em.Emit.u32_to_w64(min_pages), None{}},
    [], [], [], Vd.Wasm.valid.elems(elems), 0, refs)

def VBP.valid_is_func_code(+c: Vd.Wasm.Ctx, +ty: U32, code: Dc.Wasm.Code, +rest: List<&2, Sx.Wasm.Func>,
  h1: {RP.RP.valid_code(c, ty, code) == True{} : Bool},
  h2: {Vd.Wasm.valid.is_funcs(rest, c) == True{} : Bool}
) -> {Vd.Wasm.valid.is_funcs(Con{RP.RP.func_of(ty, code), rest}, c) == True{} : Bool}:
  match code:
    case Dc.Wasm.Code{ls, bd}:
      VBP.and_intro(Vd.Wasm.valid.is_func.of(c, Vd.Wasm.valid.functype(c, ty), ls, bd),
        Vd.Wasm.valid.is_funcs(rest, c), h1, h2)

def VBP.valid_is_funcs_8(
  +c: Vd.Wasm.Ctx,
  +t0: U32, +t1: U32, +t2: U32, +t3: U32, +t4: U32, +t5: U32, +t6: U32, +t7: U32,
  +c0: Dc.Wasm.Code, +c1: Dc.Wasm.Code, +c2: Dc.Wasm.Code, +c3: Dc.Wasm.Code,
  +c4: Dc.Wasm.Code, +c5: Dc.Wasm.Code, +c6: Dc.Wasm.Code, +c7: Dc.Wasm.Code,
  +rest: List<&2, Sx.Wasm.Func>,
  h0: {RP.RP.valid_code(c, t0, c0) == True{} : Bool},
  h1: {RP.RP.valid_code(c, t1, c1) == True{} : Bool},
  h2: {RP.RP.valid_code(c, t2, c2) == True{} : Bool},
  h3: {RP.RP.valid_code(c, t3, c3) == True{} : Bool},
  h4: {RP.RP.valid_code(c, t4, c4) == True{} : Bool},
  h5: {RP.RP.valid_code(c, t5, c5) == True{} : Bool},
  h6: {RP.RP.valid_code(c, t6, c6) == True{} : Bool},
  h7: {RP.RP.valid_code(c, t7, c7) == True{} : Bool},
  hrest: {Vd.Wasm.valid.is_funcs(rest, c) == True{} : Bool}
) -> {Vd.Wasm.valid.is_funcs(
        Con{RP.RP.func_of(t0, c0), Con{RP.RP.func_of(t1, c1), Con{RP.RP.func_of(t2, c2), Con{RP.RP.func_of(t3, c3),
        Con{RP.RP.func_of(t4, c4), Con{RP.RP.func_of(t5, c5), Con{RP.RP.func_of(t6, c6), Con{RP.RP.func_of(t7, c7), rest}}}}}}}},
        c) == True{} : Bool}:
  +s7 = VBP.valid_is_func_code(c, t7, c7, rest, h7, hrest)
  +s6 = VBP.valid_is_func_code(c, t6, c6, Con{RP.RP.func_of(t7, c7), rest}, h6, s7)
  +s5 = VBP.valid_is_func_code(c, t5, c5, Con{RP.RP.func_of(t6, c6), Con{RP.RP.func_of(t7, c7), rest}}, h5, s6)
  +s4 = VBP.valid_is_func_code(c, t4, c4, Con{RP.RP.func_of(t5, c5), Con{RP.RP.func_of(t6, c6), Con{RP.RP.func_of(t7, c7), rest}}}, h4, s5)
  +s3 = VBP.valid_is_func_code(c, t3, c3, Con{RP.RP.func_of(t4, c4), Con{RP.RP.func_of(t5, c5), Con{RP.RP.func_of(t6, c6), Con{RP.RP.func_of(t7, c7), rest}}}}, h3, s4)
  +s2 = VBP.valid_is_func_code(c, t2, c2, Con{RP.RP.func_of(t3, c3), Con{RP.RP.func_of(t4, c4), Con{RP.RP.func_of(t5, c5), Con{RP.RP.func_of(t6, c6), Con{RP.RP.func_of(t7, c7), rest}}}}}, h2, s3)
  +s1 = VBP.valid_is_func_code(c, t1, c1, Con{RP.RP.func_of(t2, c2), Con{RP.RP.func_of(t3, c3), Con{RP.RP.func_of(t4, c4), Con{RP.RP.func_of(t5, c5), Con{RP.RP.func_of(t6, c6), Con{RP.RP.func_of(t7, c7), rest}}}}}}, h1, s2)
  VBP.valid_is_func_code(c, t0, c0, Con{RP.RP.func_of(t1, c1), Con{RP.RP.func_of(t2, c2), Con{RP.RP.func_of(t3, c3), Con{RP.RP.func_of(t4, c4), Con{RP.RP.func_of(t5, c5), Con{RP.RP.func_of(t6, c6), Con{RP.RP.func_of(t7, c7), rest}}}}}}}, h0, s1)

def VBP.rt_funcs_app_eq(+entry_fn: U32, +rest: List<&2, Sx.Wasm.Func>) ->
  {List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), rest) ==
   Con{RP.RP.func_of(0, RP.RP.code.host_alloc()), Con{RP.RP.func_of(1, RP.RP.code.host_run(entry_fn)),
   Con{RP.RP.func_of(3, RP.RP.code.rt_alloc()), Con{RP.RP.func_of(3, RP.RP.code.rt_inc()),
   Con{RP.RP.func_of(3, RP.RP.code.rt_dec()), Con{RP.RP.func_of(4, RP.RP.code.rt_reuse_fb()),
   Con{RP.RP.func_of(5, RP.RP.code.rt_v128_eq()), Con{RP.RP.func_of(4, RP.RP.code.rt_hash64()), rest}}}}}}}}
     : List<&2, Sx.Wasm.Func>}:
  {==}

def VBP.linked_ctx_eq(
  +extra_arity: Nat, +min_pages: U32,
  +tables: List<&2, Sx.Wasm.Table>, +elems: List<&2, Sx.Wasm.Elem>, +user_types: List<&2, U32>
) -> {VBP.linked_ctx(extra_arity, min_pages, tables, elems, user_types) ==
      RP.RP.ctx(VBP.spec_bir_types(extra_arity, 4n),
        Vd.Wasm.valid.canon(VBP.linked_types(extra_arity), VBP.linked_types(extra_arity), [], 0),
        user_types, Vd.Wasm.valid.tables(tables), Sx.Wasm.Limits{Em.Emit.u32_to_w64(min_pages), None{}},
        [], [], [], Vd.Wasm.valid.elems(elems), 0,
        Vd.Wasm.valid.refs.tables(tables, Vd.Wasm.valid.refs.elems(elems, [0, 1]))) : Vd.Wasm.Ctx}:
  {==}

def VBP.valid_is_funcs_linked(
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +tables: List<&2, Sx.Wasm.Table>, +elems: List<&2, Sx.Wasm.Elem>,
  +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +hentry: {Vd.Wasm.valid.func(VBP.linked_ctx(extra_arity, min_pages, tables, elems, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.user_funcs_wf(VBP.linked_ctx(extra_arity, min_pages, tables, elems, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Vd.Wasm.valid.is_funcs(
        List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(user_types, user_funcs)),
        VBP.linked_ctx(extra_arity, min_pages, tables, elems, user_types)) == True{} : Bool}:
  +et = VBP.spec_bir_types(extra_arity, 4n)
  +ts = VBP.linked_types(extra_arity)
  +cn = Vd.Wasm.valid.canon(ts, ts, [], 0)
  +tb = Vd.Wasm.valid.tables(tables)
  +lim: Sx.Wasm.Limits = Sx.Wasm.Limits{Em.Emit.u32_to_w64(min_pages), None{}}
  +el = Vd.Wasm.valid.elems(elems)
  +rf = Vd.Wasm.valid.refs.tables(tables, Vd.Wasm.valid.refs.elems(elems, [0, 1]))
  +c = RP.RP.ctx(et, cn, user_types, tb, lim, [], [], [], el, 0, rf)
  +ec = VBP.linked_ctx_eq(extra_arity, min_pages, tables, elems, user_types)
  +hentry2: {Vd.Wasm.valid.func(c, entry_fn) == Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>} =
    (%ec : {Vd.Wasm.valid.func(_, entry_fn) == Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>}; hentry)
  +hwf2: {VBP.user_funcs_wf(c, user_types, user_funcs) == True{} : Bool} =
    (%ec : {VBP.user_funcs_wf(_, user_types, user_funcs) == True{} : Bool}; hwf)
  %Equal.sym(List<&2, Sx.Wasm.Func>,
    List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(user_types, user_funcs)),
    Con{RP.RP.func_of(0, RP.RP.code.host_alloc()), Con{RP.RP.func_of(1, RP.RP.code.host_run(entry_fn)),
    Con{RP.RP.func_of(3, RP.RP.code.rt_alloc()), Con{RP.RP.func_of(3, RP.RP.code.rt_inc()),
    Con{RP.RP.func_of(3, RP.RP.code.rt_dec()), Con{RP.RP.func_of(4, RP.RP.code.rt_reuse_fb()),
    Con{RP.RP.func_of(5, RP.RP.code.rt_v128_eq()), Con{RP.RP.func_of(4, RP.RP.code.rt_hash64()), VBP.user_funcs_of(user_types, user_funcs)}}}}}}}},
    VBP.rt_funcs_app_eq(entry_fn, VBP.user_funcs_of(user_types, user_funcs))) :
    {Vd.Wasm.valid.is_funcs(_, VBP.linked_ctx(extra_arity, min_pages, tables, elems, user_types)) == True{} : Bool}
  %Equal.sym(Vd.Wasm.Ctx, VBP.linked_ctx(extra_arity, min_pages, tables, elems, user_types), c, ec) :
    {Vd.Wasm.valid.is_funcs(
      Con{RP.RP.func_of(0, RP.RP.code.host_alloc()), Con{RP.RP.func_of(1, RP.RP.code.host_run(entry_fn)),
      Con{RP.RP.func_of(3, RP.RP.code.rt_alloc()), Con{RP.RP.func_of(3, RP.RP.code.rt_inc()),
      Con{RP.RP.func_of(3, RP.RP.code.rt_dec()), Con{RP.RP.func_of(4, RP.RP.code.rt_reuse_fb()),
      Con{RP.RP.func_of(5, RP.RP.code.rt_v128_eq()), Con{RP.RP.func_of(4, RP.RP.code.rt_hash64()), VBP.user_funcs_of(user_types, user_funcs)}}}}}}}},
      _) == True{} : Bool}
  VBP.valid_is_funcs_8(c, 0, 1, 3, 3, 3, 4, 5, 4,
    RP.RP.code.host_alloc(), RP.RP.code.host_run(entry_fn), RP.RP.code.rt_alloc(), RP.RP.code.rt_inc(),
    RP.RP.code.rt_dec(), RP.RP.code.rt_reuse_fb(), RP.RP.code.rt_v128_eq(), RP.RP.code.rt_hash64(),
    VBP.user_funcs_of(user_types, user_funcs),
    RP.RP.valid_host_alloc(et, cn, user_types, tb, lim, [], [], [], el, 0, rf),
    RP.RP.valid_host_run(et, cn, user_types, tb, lim, [], [], [], el, 0, rf, entry_fn, hentry2),
    RP.RP.valid_rt_alloc(et, cn, user_types, tb, lim, [], [], [], el, 0, rf),
    RP.RP.valid_rt_inc(et, cn, user_types, tb, lim, [], [], [], el, 0, rf),
    RP.RP.valid_rt_dec(et, cn, user_types, tb, lim, [], [], [], el, 0, rf),
    RP.RP.valid_rt_reuse_fb(et, cn, user_types, tb, lim, [], [], [], el, 0, rf),
    RP.RP.valid_rt_v128_eq(et, cn, user_types, tb, lim, [], [], [], el, 0, rf),
    RP.RP.valid_rt_hash64(et, cn, user_types, tb, lim, [], [], [], el, 0, rf),
    VBP.valid_user_funcs(c, user_types, user_funcs, {==}, hwf2))

def VBP.valid_is_exports_linked(
  +ts: List<&2, Sx.Wasm.Functype>, +cn: List<&2, U32>, +ef: List<&2, U32>,
  +tb: List<&2, Sx.Wasm.Tabletype>, m0: Sx.Wasm.Memtype, +em: List<&2, Sx.Wasm.Memtype>,
  +gs: List<&2, Sx.Wasm.Globaltype>, +tg: List<&2, U32>, +el: List<&2, Sx.Wasm.Valtype>,
  +dt: U32, +rf: List<&2, U32>
) -> {Vd.Wasm.valid.is_exports(VBP.linked_exports(),
        Vd.Wasm.Ctx{ts, cn, List.append(&2, U32, Rt.Rt.type_indices(), ef), tb, Con{m0, em}, gs, tg, el, dt, rf, [], []}) == True{} : Bool}:
  match m0:
    case Sx.Wasm.Memtype{_, _}:
      {==}

def VBP.valid_refs_globals_linked(min_pages: U32, +rf: List<&2, U32>) ->
  {Vd.Wasm.valid.refs.globals(VBP.linked_globals(min_pages), rf) == rf : List<&2, U32>}:
  {==}

def VBP.valid_globals_linked(min_pages: U32) ->
  {Vd.Wasm.valid.globals(VBP.linked_globals(min_pages)) == RP.RP.base_globals() : List<&2, Sx.Wasm.Globaltype>}:
  {==}

def VBP.valid_refs_exports_linked() ->
  {Vd.Wasm.valid.refs.exports(VBP.linked_exports()) == [0, 1] : List<&2, U32>}:
  {==}

def VBP.valid_module_combine(
  +types: List<&2, Sx.Wasm.Functype>, +funcs: List<&2, Sx.Wasm.Func>, +ftypes: List<&2, U32>,
  +tables: List<&2, Sx.Wasm.Table>, +mems: List<&2, Sx.Wasm.Memtype>,
  +globals: List<&2, Sx.Wasm.Global>, +gtypes: List<&2, Sx.Wasm.Globaltype>,
  +elems: List<&2, Sx.Wasm.Elem>, +exports: List<&2, Sx.Wasm.Export>, +refs: List<&2, U32>,
  hft: {Vd.Wasm.valid.funcs(funcs) == ftypes : List<&2, U32>},
  hgt: {Vd.Wasm.valid.globals(globals) == gtypes : List<&2, Sx.Wasm.Globaltype>},
  hrefs: {Vd.Wasm.valid.refs.globals(globals, Vd.Wasm.valid.refs.tables(tables,
            Vd.Wasm.valid.refs.elems(elems, Vd.Wasm.valid.refs.exports(exports)))) == refs : List<&2, U32>},
  htypes: {Vd.Wasm.valid.is_types(types, 0) == True{} : Bool},
  hglobals: {Vd.Wasm.valid.is_globals(globals,
               Vd.Wasm.Ctx{types, Vd.Wasm.valid.canon(types, types, [], 0), ftypes, Vd.Wasm.valid.tables(tables), mems, gtypes, [], Vd.Wasm.valid.elems(elems), 0, refs, [], []},
               []) == True{} : Bool},
  hmems: {Vd.Wasm.valid.is_mems(mems) == True{} : Bool},
  htables: {Vd.Wasm.valid.is_tables(tables,
              Vd.Wasm.Ctx{types, Vd.Wasm.valid.canon(types, types, [], 0), ftypes, Vd.Wasm.valid.tables(tables), mems, [], [], Vd.Wasm.valid.elems(elems), 0, refs, [], []}) == True{} : Bool},
  hfuncs: {Vd.Wasm.valid.is_funcs(funcs,
             Vd.Wasm.Ctx{types, Vd.Wasm.valid.canon(types, types, [], 0), ftypes, Vd.Wasm.valid.tables(tables), mems, gtypes, [], Vd.Wasm.valid.elems(elems), 0, refs, [], []}) == True{} : Bool},
  helems: {Vd.Wasm.valid.is_elems(elems,
             Vd.Wasm.Ctx{types, Vd.Wasm.valid.canon(types, types, [], 0), ftypes, Vd.Wasm.valid.tables(tables), mems, gtypes, [], Vd.Wasm.valid.elems(elems), 0, refs, [], []}) == True{} : Bool},
  hexports: {Vd.Wasm.valid.is_exports(exports,
               Vd.Wasm.Ctx{types, Vd.Wasm.valid.canon(types, types, [], 0), ftypes, Vd.Wasm.valid.tables(tables), mems, gtypes, [], Vd.Wasm.valid.elems(elems), 0, refs, [], []}) == True{} : Bool}
) -> {Vd.Wasm.valid.module(Sx.Wasm.Module{types, funcs, tables, mems, globals, [], elems, [], None{}, exports}) == True{} : Bool}:
  +cn = Vd.Wasm.valid.canon(types, types, [], 0)
  +tb = Vd.Wasm.valid.tables(tables)
  +el = Vd.Wasm.valid.elems(elems)
  +c: Vd.Wasm.Ctx = Vd.Wasm.Ctx{types, cn, ftypes, tb, mems, gtypes, [], el, 0, refs, [], []}
  +c_ng: Vd.Wasm.Ctx = Vd.Wasm.Ctx{types, cn, ftypes, tb, mems, [], [], el, 0, refs, [], []}
  %Equal.sym(List<&2, U32>,
    Vd.Wasm.valid.refs.globals(globals, Vd.Wasm.valid.refs.tables(tables,
      Vd.Wasm.valid.refs.elems(elems, Vd.Wasm.valid.refs.exports(exports)))),
    refs, hrefs) :
    {Vd.Wasm.valid.is_types(types, 0) && True{} &&
      Vd.Wasm.valid.is_globals(globals, Vd.Wasm.Ctx{types, cn, Vd.Wasm.valid.funcs(funcs), tb, mems, Vd.Wasm.valid.globals(globals), [], el, 0, _, [], []}, []) &&
      Vd.Wasm.valid.is_mems(mems) &&
      Vd.Wasm.valid.is_tables(tables, Vd.Wasm.Ctx{types, cn, Vd.Wasm.valid.funcs(funcs), tb, mems, [], [], el, 0, _, [], []}) &&
      Vd.Wasm.valid.is_funcs(funcs, Vd.Wasm.Ctx{types, cn, Vd.Wasm.valid.funcs(funcs), tb, mems, Vd.Wasm.valid.globals(globals), [], el, 0, _, [], []}) &&
      True{} &&
      Vd.Wasm.valid.is_elems(elems, Vd.Wasm.Ctx{types, cn, Vd.Wasm.valid.funcs(funcs), tb, mems, Vd.Wasm.valid.globals(globals), [], el, 0, _, [], []}) &&
      True{} &&
      Vd.Wasm.valid.is_exports(exports, Vd.Wasm.Ctx{types, cn, Vd.Wasm.valid.funcs(funcs), tb, mems, Vd.Wasm.valid.globals(globals), [], el, 0, _, [], []}) == True{} : Bool}
  %Equal.sym(List<&2, U32>, Vd.Wasm.valid.funcs(funcs), ftypes, hft) :
    {Vd.Wasm.valid.is_types(types, 0) && True{} &&
      Vd.Wasm.valid.is_globals(globals, Vd.Wasm.Ctx{types, cn, _, tb, mems, Vd.Wasm.valid.globals(globals), [], el, 0, refs, [], []}, []) &&
      Vd.Wasm.valid.is_mems(mems) &&
      Vd.Wasm.valid.is_tables(tables, Vd.Wasm.Ctx{types, cn, _, tb, mems, [], [], el, 0, refs, [], []}) &&
      Vd.Wasm.valid.is_funcs(funcs, Vd.Wasm.Ctx{types, cn, _, tb, mems, Vd.Wasm.valid.globals(globals), [], el, 0, refs, [], []}) &&
      True{} &&
      Vd.Wasm.valid.is_elems(elems, Vd.Wasm.Ctx{types, cn, _, tb, mems, Vd.Wasm.valid.globals(globals), [], el, 0, refs, [], []}) &&
      True{} &&
      Vd.Wasm.valid.is_exports(exports, Vd.Wasm.Ctx{types, cn, _, tb, mems, Vd.Wasm.valid.globals(globals), [], el, 0, refs, [], []}) == True{} : Bool}
  %Equal.sym(List<&2, Sx.Wasm.Globaltype>, Vd.Wasm.valid.globals(globals), gtypes, hgt) :
    {Vd.Wasm.valid.is_types(types, 0) && True{} &&
      Vd.Wasm.valid.is_globals(globals, Vd.Wasm.Ctx{types, cn, ftypes, tb, mems, _, [], el, 0, refs, [], []}, []) &&
      Vd.Wasm.valid.is_mems(mems) &&
      Vd.Wasm.valid.is_tables(tables, c_ng) &&
      Vd.Wasm.valid.is_funcs(funcs, Vd.Wasm.Ctx{types, cn, ftypes, tb, mems, _, [], el, 0, refs, [], []}) &&
      True{} &&
      Vd.Wasm.valid.is_elems(elems, Vd.Wasm.Ctx{types, cn, ftypes, tb, mems, _, [], el, 0, refs, [], []}) &&
      True{} &&
      Vd.Wasm.valid.is_exports(exports, Vd.Wasm.Ctx{types, cn, ftypes, tb, mems, _, [], el, 0, refs, [], []}) == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_types(types, 0), True{}, htypes) :
    {_ && True{} && Vd.Wasm.valid.is_globals(globals, c, []) && Vd.Wasm.valid.is_mems(mems) &&
      Vd.Wasm.valid.is_tables(tables, c_ng) && Vd.Wasm.valid.is_funcs(funcs, c) && True{} &&
      Vd.Wasm.valid.is_elems(elems, c) && True{} && Vd.Wasm.valid.is_exports(exports, c) == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_globals(globals, c, []), True{}, hglobals) :
    {_ && Vd.Wasm.valid.is_mems(mems) && Vd.Wasm.valid.is_tables(tables, c_ng) &&
      Vd.Wasm.valid.is_funcs(funcs, c) && True{} && Vd.Wasm.valid.is_elems(elems, c) &&
      True{} && Vd.Wasm.valid.is_exports(exports, c) == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_mems(mems), True{}, hmems) :
    {_ && Vd.Wasm.valid.is_tables(tables, c_ng) && Vd.Wasm.valid.is_funcs(funcs, c) &&
      True{} && Vd.Wasm.valid.is_elems(elems, c) && True{} && Vd.Wasm.valid.is_exports(exports, c) == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_tables(tables, c_ng), True{}, htables) :
    {_ && Vd.Wasm.valid.is_funcs(funcs, c) && True{} && Vd.Wasm.valid.is_elems(elems, c) &&
      True{} && Vd.Wasm.valid.is_exports(exports, c) == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_funcs(funcs, c), True{}, hfuncs) :
    {_ && True{} && Vd.Wasm.valid.is_elems(elems, c) && True{} && Vd.Wasm.valid.is_exports(exports, c) == True{} : Bool}
  %Equal.sym(Bool, Vd.Wasm.valid.is_elems(elems, c), True{}, helems) :
    {_ && True{} && Vd.Wasm.valid.is_exports(exports, c) == True{} : Bool}
  hexports

def VBP.valid_is_funcs_ctx_cast(
  +fs: List<&2, Sx.Wasm.Func>, +c1: Vd.Wasm.Ctx, +c2: Vd.Wasm.Ctx,
  ec: {c1 == c2 : Vd.Wasm.Ctx},
  h: {Vd.Wasm.valid.is_funcs(fs, c1) == True{} : Bool}
) -> {Vd.Wasm.valid.is_funcs(fs, c2) == True{} : Bool}:
  %ec : {Vd.Wasm.valid.is_funcs(fs, _) == True{} : Bool}
  h

def VBP.linked_ctx_is_raw_empty(
  +extra_arity: Nat, +min_pages: U32, +user_types: List<&2, U32>
) -> {VBP.linked_ctx(extra_arity, min_pages, [], [], user_types) ==
      Vd.Wasm.Ctx{VBP.linked_types(extra_arity),
        Vd.Wasm.valid.canon(VBP.linked_types(extra_arity), VBP.linked_types(extra_arity), [], 0),
        List.append(&2, U32, Rt.Rt.type_indices(), user_types),
        Vd.Wasm.valid.tables([]), [VBP.linked_mem(min_pages)], RP.RP.base_globals(), [],
        Vd.Wasm.valid.elems([]), 0, [0, 1], [], []} : Vd.Wasm.Ctx}:
  {==}

def VBP.linked_ctx_is_raw_table(
  +extra_arity: Nat, +min_pages: U32, +ncl: U32, +fns: List<&2, U32>, +user_types: List<&2, U32>
) -> {VBP.linked_ctx(extra_arity, min_pages, [VBP.closure_table(ncl)], [VBP.closure_elem(fns)], user_types) ==
      Vd.Wasm.Ctx{VBP.linked_types(extra_arity),
        Vd.Wasm.valid.canon(VBP.linked_types(extra_arity), VBP.linked_types(extra_arity), [], 0),
        List.append(&2, U32, Rt.Rt.type_indices(), user_types),
        Vd.Wasm.valid.tables([VBP.closure_table(ncl)]), [VBP.linked_mem(min_pages)], RP.RP.base_globals(), [],
        Vd.Wasm.valid.elems([VBP.closure_elem(fns)]), 0,
        Vd.Wasm.valid.refs.exprs(ETP.ETP.spec_ref_exprs(fns), [0, 1]), [], []} : Vd.Wasm.Ctx}:
  {==}

# PUBLIC THEOREM 7: Universal Wasm 3.0 validation for ANY `Emit.link` module!
def VBP.valid_link(
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +hmem: {U32.is_le(min_pages, 65536) == True{} : Bool},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.user_funcs_wf(VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), user_types, user_funcs) == True{} : Bool}
) -> {Vd.Wasm.valid.module(VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)) == True{} : Bool}:
  +all_fs = List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(user_types, user_funcs))
  +all_ft = List.append(&2, U32, Rt.Rt.type_indices(), user_types)
  +ts = VBP.linked_types(extra_arity)
  +cn = Vd.Wasm.valid.canon(ts, ts, [], 0)
  +c_raw: Vd.Wasm.Ctx = Vd.Wasm.Ctx{ts, cn, all_ft, Vd.Wasm.valid.tables([]), [VBP.linked_mem(min_pages)], RP.RP.base_globals(), [], Vd.Wasm.valid.elems([]), 0, [0, 1], [], []}
  +hrefs = Equal.trans(List<&2, U32>,
    Vd.Wasm.valid.refs.globals(VBP.linked_globals(min_pages), Vd.Wasm.valid.refs.exports(VBP.linked_exports())),
    Vd.Wasm.valid.refs.exports(VBP.linked_exports()), [0, 1],
    VBP.valid_refs_globals_linked(min_pages, Vd.Wasm.valid.refs.exports(VBP.linked_exports())),
    VBP.valid_refs_exports_linked())
  VBP.valid_module_combine(ts, all_fs, all_ft, [], [VBP.linked_mem(min_pages)],
    VBP.linked_globals(min_pages), RP.RP.base_globals(), [], VBP.linked_exports(), [0, 1],
    VBP.valid_funcs_linked(entry_fn, user_types, user_funcs, hlen),
    VBP.valid_globals_linked(min_pages),
    hrefs,
    VBP.valid_is_types(extra_arity),
    VBP.valid_is_globals(min_pages, c_raw),
    VBP.valid_is_mems(min_pages, hmem),
    {==},
    VBP.valid_is_funcs_ctx_cast(all_fs, VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), c_raw,
      VBP.linked_ctx_is_raw_empty(extra_arity, min_pages, user_types),
      VBP.valid_is_funcs_linked(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs, hentry, hwf)),
    {==},
    VBP.valid_is_exports_linked(ts, cn, user_types, [], VBP.linked_mem(min_pages), [], RP.RP.base_globals(), [], [], 0, [0, 1]))

def VBP.linked_ctx_with_table(
  extra_arity: Nat, min_pages: U32,
  closure_fns: List<&2, U32>, user_types: List<&2, U32>
) -> Vd.Wasm.Ctx:
  match closure_fns:
    case Nil{}:
      VBP.linked_ctx(extra_arity, min_pages, [], [], user_types)
    case Con{+h, +t}:
      VBP.linked_ctx(extra_arity, min_pages,
        [VBP.closure_table(Em.Emit.len(U32, Con{h, t}))],
        [VBP.closure_elem(Con{h, t})], user_types)

def VBP.valid_module_cast(
  +m1: Sx.Wasm.Module, +m2: Sx.Wasm.Module,
  em: {m1 == m2 : Sx.Wasm.Module},
  h: {Vd.Wasm.valid.module(m2) == True{} : Bool}
) -> {Vd.Wasm.valid.module(m1) == True{} : Bool}:
  %Equal.sym(Sx.Wasm.Module, m1, m2, em) : {Vd.Wasm.valid.module(_) == True{} : Bool}
  h

def VBP.linked_ctx_with_table_nil(
  +extra_arity: Nat, +min_pages: U32, +user_types: List<&2, U32>
) -> {VBP.linked_ctx_with_table(extra_arity, min_pages, Nil{}, user_types) ==
      VBP.linked_ctx(extra_arity, min_pages, [], [], user_types) : Vd.Wasm.Ctx}:
  {==}

def VBP.linked_ctx_with_table_cons(
  +extra_arity: Nat, +min_pages: U32, +h: U32, +t: List<&2, U32>, +user_types: List<&2, U32>
) -> {VBP.linked_ctx_with_table(extra_arity, min_pages, Con{h, t}, user_types) ==
      VBP.linked_ctx(extra_arity, min_pages,
        [VBP.closure_table(Em.Emit.len(U32, Con{h, t}))],
        [VBP.closure_elem(Con{h, t})], user_types) : Vd.Wasm.Ctx}:
  {==}

# PUBLIC THEOREM 8: Universal Wasm 3.0 validation for ANY `EmitTable.link_with_table` module!
def VBP.valid_link_with_table(
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  closure_fns: List<&2, U32>, +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +hmem: {U32.is_le(min_pages, 65536) == True{} : Bool},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat},
  +hcl: {VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), closure_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.linked_ctx_with_table(extra_arity, min_pages, closure_fns, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.user_funcs_wf(VBP.linked_ctx_with_table(extra_arity, min_pages, closure_fns, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Vd.Wasm.valid.module(VBP.linked_module_with_table(extra_arity, min_pages, entry_fn, closure_fns, user_types, user_funcs)) == True{} : Bool}:
  match closure_fns:
    case Nil{}:
      +ec_nil = VBP.linked_ctx_with_table_nil(extra_arity, min_pages, user_types)
      +hentry0: {Vd.Wasm.valid.func(VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), entry_fn) ==
                 Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>} =
        (%ec_nil : {Vd.Wasm.valid.func(_, entry_fn) == Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>}; hentry)
      +hwf0: {VBP.user_funcs_wf(VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), user_types, user_funcs) == True{} : Bool} =
        (%ec_nil : {VBP.user_funcs_wf(_, user_types, user_funcs) == True{} : Bool}; hwf)
      VBP.valid_module_cast(
        VBP.linked_module_with_table(extra_arity, min_pages, entry_fn, Nil{}, user_types, user_funcs),
        VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs),
        {==},
        VBP.valid_link(extra_arity, min_pages, entry_fn, user_types, user_funcs, hmem, hlen, hentry0, hwf0))
    case Con{+ch, +ct}:
      +fns = {Con{ch, ct} : List<&2, U32>}
      +ncl = Em.Emit.len(U32, fns)
      +all_fs = List.append(&2, Sx.Wasm.Func, VBP.rt_funcs(entry_fn), VBP.user_funcs_of(user_types, user_funcs))
      +all_ft = List.append(&2, U32, Rt.Rt.type_indices(), user_types)
      +ts = VBP.linked_types(extra_arity)
      +cn = Vd.Wasm.valid.canon(ts, ts, [], 0)
      +tab = VBP.closure_table(ncl)
      +el = VBP.closure_elem(fns)
      +rf = Vd.Wasm.valid.refs.exprs(ETP.ETP.spec_ref_exprs(fns), [0, 1])
      +c_raw: Vd.Wasm.Ctx = Vd.Wasm.Ctx{ts, cn, all_ft, Vd.Wasm.valid.tables([tab]), [VBP.linked_mem(min_pages)], RP.RP.base_globals(), [], Vd.Wasm.valid.elems([el]), 0, rf, [], []}
      +ec_wt = VBP.linked_ctx_with_table_cons(extra_arity, min_pages, ch, ct, user_types)
      +hentry2: {Vd.Wasm.valid.func(VBP.linked_ctx(extra_arity, min_pages, [tab], [el], user_types), entry_fn) ==
                 Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>} =
        (%ec_wt : {Vd.Wasm.valid.func(_, entry_fn) == Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>}; hentry)
      +hwf2: {VBP.user_funcs_wf(VBP.linked_ctx(extra_arity, min_pages, [tab], [el], user_types), user_types, user_funcs) == True{} : Bool} =
        (%ec_wt : {VBP.user_funcs_wf(_, user_types, user_funcs) == True{} : Bool}; hwf)
      +hnt = VBP.ntypes_gt4(extra_arity, hfit_ty)
      +hrefs = Equal.trans(List<&2, U32>,
        Vd.Wasm.valid.refs.globals(VBP.linked_globals(min_pages),
          Vd.Wasm.valid.refs.tables([tab], Vd.Wasm.valid.refs.elems([el], Vd.Wasm.valid.refs.exports(VBP.linked_exports())))),
        Vd.Wasm.valid.refs.tables([tab], Vd.Wasm.valid.refs.elems([el], Vd.Wasm.valid.refs.exports(VBP.linked_exports()))),
        rf,
        VBP.valid_refs_globals_linked(min_pages,
          Vd.Wasm.valid.refs.tables([tab], Vd.Wasm.valid.refs.elems([el], Vd.Wasm.valid.refs.exports(VBP.linked_exports())))),
        Equal.cong(List<&2, U32>, List<&2, U32>,
          x => Vd.Wasm.valid.refs.exprs(ETP.ETP.spec_ref_exprs(fns), x),
          Vd.Wasm.valid.refs.exports(VBP.linked_exports()), [0, 1],
          VBP.valid_refs_exports_linked()))
      VBP.valid_module_cast(
        VBP.linked_module_with_table(extra_arity, min_pages, entry_fn, fns, user_types, user_funcs),
        Sx.Wasm.Module{ts, all_fs, [tab], [VBP.linked_mem(min_pages)], VBP.linked_globals(min_pages), [], [el], [], None{}, VBP.linked_exports()},
        {==},
        VBP.valid_module_combine(ts, all_fs, all_ft, [tab], [VBP.linked_mem(min_pages)],
          VBP.linked_globals(min_pages), RP.RP.base_globals(), [el], VBP.linked_exports(), rf,
          VBP.valid_funcs_linked(entry_fn, user_types, user_funcs, hlen),
          VBP.valid_globals_linked(min_pages),
          hrefs,
          VBP.valid_is_types(extra_arity),
          VBP.valid_is_globals(min_pages, c_raw),
          VBP.valid_is_mems(min_pages, hmem),
          VBP.valid_is_tables_closure(extra_arity, ncl, all_ft, [VBP.linked_mem(min_pages)],
            Vd.Wasm.valid.elems([el]), rf, hnt),
          VBP.valid_is_funcs_ctx_cast(all_fs, VBP.linked_ctx(extra_arity, min_pages, [tab], [el], user_types), c_raw,
            VBP.linked_ctx_is_raw_table(extra_arity, min_pages, ncl, fns, user_types),
            VBP.valid_is_funcs_linked(extra_arity, min_pages, entry_fn, [tab], [el], user_types, user_funcs, hentry2, hwf2)),
          VBP.valid_is_elems_closure(extra_arity, ncl, fns, all_ft, [VBP.linked_mem(min_pages)], RP.RP.base_globals(), hnt, hcl),
          VBP.valid_is_exports_linked(ts, cn, user_types, Vd.Wasm.valid.tables([tab]), VBP.linked_mem(min_pages), [], RP.RP.base_globals(), [], Vd.Wasm.valid.elems([el]), 0, rf)))

# --- Host ABI Witness & Universal `in_subset` Theorems (Batch & Session) ---

def VBP.linked_host_abi(
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +tables: List<&2, Sx.Wasm.Table>, +elems: List<&2, Sx.Wasm.Elem>,
  +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>
) -> SubP.SubP.HostAbi(VBP.linked_module(extra_arity, min_pages, entry_fn, tables, elems, user_types, user_funcs)):
  Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==},
    Tuple{SubP.SubP.code_locals(RP.RP.code.host_alloc()), Tuple{SubP.SubP.code_body(RP.RP.code.host_alloc()), Tuple{{==},
    Tuple{SubP.SubP.code_locals(RP.RP.code.host_run(entry_fn)), Tuple{SubP.SubP.code_body(RP.RP.code.host_run(entry_fn)), Tuple{{==},
    Tuple{{==}, {==}}}}}}}}}}}}

def VBP.linked_host_abi_with_table(
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  closure_fns: List<&2, U32>,
  +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>
) -> SubP.SubP.HostAbi(VBP.linked_module_with_table(extra_arity, min_pages, entry_fn, closure_fns, user_types, user_funcs)):
  match closure_fns:
    case Nil{}:
      VBP.linked_host_abi(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs)
    case Con{+h, +t}:
      VBP.linked_host_abi(extra_arity, min_pages, entry_fn,
        [VBP.closure_table(Em.Emit.len(U32, Con{h, t}))],
        [VBP.closure_elem(Con{h, t})], user_types, user_funcs)

# PUBLIC THEOREM 9: Universal batch `in_subset` for ANY `Emit.link` module!
def VBP.link_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              Rt.Rt.bodies(entry_fn), units, names)) : Nat},
  +hmem: {U32.is_le(min_pages, 65536) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.user_funcs_wf(VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), user_types, user_funcs) == True{} : Bool}
) -> {Wn.Wasm.run(f,
        Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          Rt.Rt.bodies(entry_fn), units, names),
        i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  SubP.SubP.in_subset(f,
    Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
      Rt.Rt.bodies(entry_fn), units, names),
    VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs),
    i, eng,
    VBP.decode_link(extra_arity, min_pages, entry_fn, user_types, user_funcs, units, names, hcodes, hlen, hok, hfit),
    VBP.valid_link(extra_arity, min_pages, entry_fn, user_types, user_funcs, hmem, hlen, hentry, hwf),
    VBP.linked_host_abi(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs))

# PUBLIC THEOREM 10: Universal session `in_subset` for ANY `Emit.link` module!
def VBP.link_session_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine,
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              Rt.Rt.bodies(entry_fn), units, names)) : Nat},
  +hmem: {U32.is_le(min_pages, 65536) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.user_funcs_wf(VBP.linked_ctx(extra_arity, min_pages, [], [], user_types), user_types, user_funcs) == True{} : Bool}
) -> {Wn.Wasm.run_session(f,
        Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          Rt.Rt.bodies(entry_fn), units, names),
        i, rs, eng) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  SubP.SubP.session_in_subset(f,
    Em.Emit.link(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
      Rt.Rt.bodies(entry_fn), units, names),
    VBP.linked_module(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs),
    i, rs, eng,
    VBP.decode_link(extra_arity, min_pages, entry_fn, user_types, user_funcs, units, names, hcodes, hlen, hok, hfit),
    VBP.valid_link(extra_arity, min_pages, entry_fn, user_types, user_funcs, hmem, hlen, hentry, hwf),
    VBP.linked_host_abi(extra_arity, min_pages, entry_fn, [], [], user_types, user_funcs))

# PUBLIC THEOREM 11: Universal batch `in_subset` for ANY `EmitTable.link_with_table` module!
def VBP.link_with_table_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine,
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +closure_fns: List<&2, U32>, +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat},
  +hmem: {U32.is_le(min_pages, 65536) == True{} : Bool},
  +hcl: {VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), closure_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.linked_ctx_with_table(extra_arity, min_pages, closure_fns, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.user_funcs_wf(VBP.linked_ctx_with_table(extra_arity, min_pages, closure_fns, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Wn.Wasm.run(f,
        ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          closure_fns, Rt.Rt.bodies(entry_fn), units, names),
        i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  SubP.SubP.in_subset(f,
    ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
      closure_fns, Rt.Rt.bodies(entry_fn), units, names),
    VBP.linked_module_with_table(extra_arity, min_pages, entry_fn, closure_fns, user_types, user_funcs),
    i, eng,
    VBP.decode_link_with_table(extra_arity, min_pages, entry_fn, user_types, closure_fns, user_funcs, units, names, hcodes, hlen, hok, hfit),
    VBP.valid_link_with_table(extra_arity, min_pages, entry_fn, closure_fns, user_types, user_funcs, hmem, hlen, hfit_ty, hcl, hentry, hwf),
    VBP.linked_host_abi_with_table(extra_arity, min_pages, entry_fn, closure_fns, user_types, user_funcs))

# PUBLIC THEOREM 12: Universal session `in_subset` for ANY `EmitTable.link_with_table` module!
def VBP.link_with_table_session_in_subset(
  +f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine,
  +extra_arity: Nat, +min_pages: U32, +entry_fn: U32,
  +closure_fns: List<&2, U32>, +user_types: List<&2, U32>, +user_funcs: List<&2, Ir.Bir.Func>,
  +units: List<&2, BkEnd.CompiledUnit>, +names: List<&2, List<&2, Word(8n)>>,
  +hcodes: {Em.Emit.unit_codes(units) == VBP.emit_funcs(user_funcs) : List<&2, List<&2, Word(8n)>>},
  +hlen: {Nat.is_eq(List.length(&2, U32, user_types), List.length(&2, Ir.Bir.Func, user_funcs)) == True{} : Bool},
  +hok: {VBP.funcs_stmt_ok(user_funcs) == True{} : Bool},
  +hfit: {U32.to_nat(U32.from_nat(List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)))) ==
          List.length(&2, Word(8n),
            ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
              closure_fns, Rt.Rt.bodies(entry_fn), units, names)) : Nat},
  +hfit_ty: {U32.to_nat(U32.from_nat(6n+extra_arity)) == 6n+extra_arity : Nat},
  +hmem: {U32.is_le(min_pages, 65536) == True{} : Bool},
  +hcl: {VBP.closures_typed_4(List.append(&2, U32, Rt.Rt.type_indices(), user_types), closure_fns) == True{} : Bool},
  +hentry: {Vd.Wasm.valid.func(VBP.linked_ctx_with_table(extra_arity, min_pages, closure_fns, user_types), entry_fn) ==
            Some{RP.RP.ft_i64_2()} : Maybe<&2, Sx.Wasm.Functype>},
  +hwf: {VBP.user_funcs_wf(VBP.linked_ctx_with_table(extra_arity, min_pages, closure_fns, user_types), user_types, user_funcs) == True{} : Bool}
) -> {Wn.Wasm.run_session(f,
        ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
          closure_fns, Rt.Rt.bodies(entry_fn), units, names),
        i, rs, eng) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  SubP.SubP.session_in_subset(f,
    ET.EmitTable.link_with_table(3n+extra_arity, min_pages, List.append(&2, U32, Rt.Rt.type_indices(), user_types),
      closure_fns, Rt.Rt.bodies(entry_fn), units, names),
    VBP.linked_module_with_table(extra_arity, min_pages, entry_fn, closure_fns, user_types, user_funcs),
    i, rs, eng,
    VBP.decode_link_with_table(extra_arity, min_pages, entry_fn, user_types, closure_fns, user_funcs, units, names, hcodes, hlen, hok, hfit),
    VBP.valid_link_with_table(extra_arity, min_pages, entry_fn, closure_fns, user_types, user_funcs, hmem, hlen, hfit_ty, hcl, hentry, hwf),
    VBP.linked_host_abi_with_table(extra_arity, min_pages, entry_fn, closure_fns, user_types, user_funcs))

def VBP.emit_unit_code(id: U32, body_hash: Word(64n), deps: List<&2, U32>, f: Ir.Bir.Func) ->
  {Em.Emit.unit_codes([Em.Emit.unit(id, body_hash, deps, f)]) == [Em.Emit.func_body(f)] : List<&2, List<&2, Word(8n)>>}:
  match f:
    case Ir.Bir.Func{_, _, _, _}:
      {==}
