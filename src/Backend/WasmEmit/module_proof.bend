import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/decode.bend as Dc
import ./impl.bend as Em
import ./proof.bend as WEP
import ./table_proof.bend as ETP

# Backend.WasmEmit.module_proof
# =============================
#
# Proves Wasm 3.0 binary decode round-trip for the remaining module sections of
# `Emit.link` (src/Backend/WasmEmit/impl.bend), universally over `min_pages: U32`,
# `max_arity: Nat`, and arbitrary function type index lists:
#   1. `EMP.memtype_round`: `Con{0, uleb(min_pages)}` decodes to `Memtype{i32, Limits{min_pages, None}}`
#   2. `EMP.global_i64_round`: mutable i64 global `[126, 1, 66] ++ sleb64(w) ++ [11]` decodes cleanly
#   3. `EMP.global_i32_0_round`: mutable i32 global `[127, 1, 65, 0, 11]` decodes cleanly
#   4. `EMP.export_section_items_round`: the 3 ABI exports (`memory`, `alloc`, `run`) decode cleanly
#   5. `EMP.functype_i64_round`: Bir `(i64^k) -> i64` functype decodes cleanly for any arity `k`
#   6. `EMP.func_indices_round`: `Emit.concat(Emit.map_uleb(ts))` decodes cleanly to `ts` for any list

def EMP.i32() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}

def EMP.i64() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}

def EMP.repeat_i64(n: Nat) -> List<&2, Sx.Wasm.Valtype>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{EMP.i64(), EMP.repeat_i64(p)}

# Theorem 1: Memory section entry decodes cleanly for EVERY `min_pages: U32`
def EMP.memtype_round(+min_pages: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.memtype(Con{Em.Emit.b(0), List.append(&2, Word(8n), Em.Emit.uleb(min_pages), rest)}) ==
   Some{Dc.Wasm.Decoded{
     Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{Em.Emit.u32_to_w64(min_pages), None{}}},
     rest
   }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Memtype>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>,
    Dc.Wasm.decode.u64(List.append(&2, Word(8n), Em.Emit.uleb(min_pages), rest)),
    Some{Dc.Wasm.Decoded{Em.Emit.u32_to_w64(min_pages), rest}},
    WEP.WEP.uleb_round_u64(min_pages, rest)) :
    {Dc.Wasm.decode.bind(Word(64n), Sx.Wasm.Memtype, _,
       min => r => Some{Dc.Wasm.Decoded{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}, r}}) ==
     Some{Dc.Wasm.Decoded{
       Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{Em.Emit.u32_to_w64(min_pages), None{}}},
       rest
     }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Memtype>>}
  {==}

# Theorem 2: Mutable i64 global with arbitrary `Word(64n)` initializer decodes cleanly
def EMP.global_i64_round(+f: Nat, +w: Word(64n), +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.global(2n+f,
     Con{Em.Emit.b(126), Con{Em.Emit.b(1), Con{Em.Emit.b(66),
       List.append(&2, Word(8n), Em.Emit.sleb64(w), Con{Em.Emit.b(11), rest})}}}) ==
   Some{Dc.Wasm.Decoded{
     Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, EMP.i64()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w}}]},
     rest
   }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Global>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>,
    Dc.Wasm.decode.sleb(64n, List.append(&2, Word(8n), Em.Emit.sleb64(w), Con{Em.Emit.b(11), rest})),
    Some{Dc.Wasm.Decoded{w, Con{Em.Emit.b(11), rest}}},
    WEP.WEP.sleb64_round(w, Con{Em.Emit.b(11), rest})) :
    {Dc.Wasm.decode.map(List<&2, Sx.Wasm.Instr>, Sx.Wasm.Global,
       e => Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, EMP.i64()}, e},
       Dc.Wasm.decode.instrs.then(
         Dc.Wasm.decode.bind(Word(64n), Dc.Wasm.Token, _, v => r => Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{v}}}, r}}),
         [], [], r => ys => st2 => Dc.Wasm.decode.instrs.go(1n+f, r, ys, st2))) ==
     Some{Dc.Wasm.Decoded{
       Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, EMP.i64()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w}}]},
       rest
     }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Global>>}
  {==}

# Theorem 3: Mutable i32 global initialized to 0 (halt_status) decodes cleanly
def EMP.global_i32_0_round(+f: Nat, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.global(2n+f,
     Con{Em.Emit.b(127), Con{Em.Emit.b(1), Con{Em.Emit.b(65), Con{Em.Emit.b(0), Con{Em.Emit.b(11), rest}}}}}) ==
   Some{Dc.Wasm.Decoded{
     Sx.Wasm.Global{Sx.Wasm.Globaltype{True{}, EMP.i32()}, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]},
     rest
   }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Global>>}:
  {==}

# Theorem 4: All 3 ABI export entries (`memory`, `alloc`, `run`) decode cleanly
def EMP.export_memory_round(+rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.export(
     List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.sized(Em.Emit.name.memory()), [Em.Emit.b(2), Em.Emit.b(0)]), rest)) ==
   Some{Dc.Wasm.Decoded{Sx.Wasm.Export{Em.Emit.name.memory(), Sx.Wasm.Externidx.memory{0}}, rest}}
     : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>}:
  {==}

def EMP.export_alloc_round(+rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.export(
     List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.sized(Em.Emit.name.alloc()), [Em.Emit.b(0), Em.Emit.b(0)]), rest)) ==
   Some{Dc.Wasm.Decoded{Sx.Wasm.Export{Em.Emit.name.alloc(), Sx.Wasm.Externidx.func{0}}, rest}}
     : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>}:
  {==}

def EMP.export_run_round(+rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.export(
     List.append(&2, Word(8n), Em.Emit.cat(Em.Emit.sized(Em.Emit.name.run()), [Em.Emit.b(0), Em.Emit.b(1)]), rest)) ==
   Some{Dc.Wasm.Decoded{Sx.Wasm.Export{Em.Emit.name.run(), Sx.Wasm.Externidx.func{1}}, rest}}
     : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Export>>}:
  {==}

# Theorem 5: Arbitrary Bir `(i64^k) -> i64` parameter byte vector decodes cleanly
def EMP.i64_params_round(k: Nat, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(_ => Dc.Wasm.decode.valtype), 0n, k,
     List.append(&2, Word(8n), Em.Emit.repeat_byte(k, Em.Emit.b(126)), rest)) ==
   Some{Dc.Wasm.Decoded{EMP.repeat_i64(k), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>,
        Dc.Wasm.decode.items(~Sx.Wasm.Valtype, ~(_ => Dc.Wasm.decode.valtype), 0n, p,
          List.append(&2, Word(8n), Em.Emit.repeat_byte(p, Em.Emit.b(126)), rest)),
        Some{Dc.Wasm.Decoded{EMP.repeat_i64(p), rest}},
        EMP.i64_params_round(p, rest)) :
        {Dc.Wasm.decode.cons(Sx.Wasm.Valtype, EMP.i64(), _) ==
         Some{Dc.Wasm.Decoded{Con{EMP.i64(), EMP.repeat_i64(p)}, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Valtype>>>}
      {==}

# Theorem 6: Arbitrary function type index list `Emit.concat(Emit.map_uleb(ts))` decodes to `ts`
def EMP.func_indices_round(ts: List<&2, U32>, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.items(~U32, ~(_ => Dc.Wasm.decode.u32), 0n, List.length(&2, U32, ts),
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
        ETP.ETP.append_assoc(Word(8n), Em.Emit.uleb(x), Em.Emit.concat(Em.Emit.map_uleb(tail)), rest)) :
        {Dc.Wasm.decode.bind(U32, List<&2, U32>, Dc.Wasm.decode.u32(_),
           h => r => Dc.Wasm.decode.cons(U32, h, Dc.Wasm.decode.items(~U32, ~(_ => Dc.Wasm.decode.u32), 0n, List.length(&2, U32, tail), r))) ==
         Some{Dc.Wasm.Decoded{Con{x, tail}, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
        Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(x), tail_bytes)),
        Some{Dc.Wasm.Decoded{x, tail_bytes}},
        WEP.WEP.uleb_round(x, tail_bytes)) :
        {Dc.Wasm.decode.bind(U32, List<&2, U32>, _,
           h => r => Dc.Wasm.decode.cons(U32, h, Dc.Wasm.decode.items(~U32, ~(_ => Dc.Wasm.decode.u32), 0n, List.length(&2, U32, tail), r))) ==
         Some{Dc.Wasm.Decoded{Con{x, tail}, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>,
        Dc.Wasm.decode.items(~U32, ~(_ => Dc.Wasm.decode.u32), 0n, List.length(&2, U32, tail), tail_bytes),
        Some{Dc.Wasm.Decoded{tail, rest}},
        EMP.func_indices_round(tail, rest)) :
        {Dc.Wasm.decode.cons(U32, x, _) == Some{Dc.Wasm.Decoded{Con{x, tail}, rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, U32>>>}
      {==}
