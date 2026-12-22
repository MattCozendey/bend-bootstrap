import Base
import ../../Shared/shared.bend as Sd
import ../impl.bend as BkEnd
import ./impl.bend as Em

# Backend.WasmEmit.table
# ======================
#
# Typed funcref table (ref null 4) + active element segment emitter for
# higher-order `call_ref` closures and interactive session continuations.

def EmitTable.ref_func_exprs(fns: List<&2, U32>) -> List<&2, Word(8n)>:
  match fns:
    case Nil{}:
      []
    case Con{fn_idx, rest}:
      Em.Emit.cat(
        Con{Em.Emit.b(210), Em.Emit.cat(Em.Emit.uleb(fn_idx), [Em.Emit.b(11)])},
        EmitTable.ref_func_exprs(rest))

# Active typed element segment (flag 6) populating table 0 at offset 0 with
# `(ref null 4)` expressions `[ref.func fn_idx; end]` for each closure fn_idx.
def EmitTable.elem_section(+closure_fns: List<&2, U32>) -> List<&2, Word(8n)>:
  match closure_fns:
    case Nil{}:
      []
    case Con{h, t}:
      +fns = {Con{h, t} : List<&2, U32>}
      +seg = Em.Emit.cat(
        [Em.Emit.b(6), Em.Emit.b(0), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(99), Em.Emit.b(4)],
        Em.Emit.vec(Em.Emit.len(U32, fns), EmitTable.ref_func_exprs(fns)))
      Em.Emit.section(9, Em.Emit.vec(1, seg))

# Link a complete Wasm 3.0 binary module with an optional typed `(ref null 4)`
# closure dispatch table (table 0) + active element segment.
def EmitTable.link_with_table(
  max_arity: Nat,
  +min_pages: U32,
  type_indices: List<&2, U32>,
  +closure_fns: List<&2, U32>,
  rt_bodies: List<&2, List<&2, Word(8n)>>,
  units: List<&2, BkEnd.CompiledUnit>,
  names: List<&2, List<&2, Word(8n)>>
) -> List<&2, Word(8n)>:
  +all_bodies = List.append(&2, List<&2, Word(8n)>, rt_bodies, Em.Emit.unit_codes(units))
  +code_sec = Em.Emit.section(10, Em.Emit.vec(Em.Emit.len(List<&2, Word(8n)>, all_bodies), Em.Emit.concat(all_bodies)))
  Em.Emit.concat([
    Em.Emit.magic(),
    Em.Emit.type_section(max_arity),
    Em.Emit.func_section(type_indices),
    Em.Emit.table_section(Em.Emit.len(U32, closure_fns)),
    Em.Emit.memory_section(min_pages),
    Em.Emit.global_section(min_pages),
    Em.Emit.export_section(),
    EmitTable.elem_section(closure_fns),
    code_sec,
    Em.Emit.name_section(names)
  ])
