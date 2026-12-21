import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/decode.bend as Dc
import ./impl.bend as Em
import ./table.bend as ET
import ./proof.bend as WEP

# Backend.WasmEmit.table_proof
# ============================
#
# Proves Wasm 3.0 binary decode round-trip for typed `(ref null 4)` funcref
# tables and active element segments (src/Backend/WasmEmit/table.bend) used by
# `call_ref` closures and interactive session continuations:
#   1. `ETP.ref_func_expr_round`: single `[ref.func fn_idx; end]` expression
#   2. `ETP.ref_func_exprs_round`: vector of `ref.func` expressions for any list
#   3. `ETP.table_entry_round`: typed `(ref null 4)` table entry for any size
#   4. `ETP.elem_entry_round`: active flag-6 typed element segment for any list

def ETP.append_assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{h, r},
        List.append(&2, A, List.append(&2, A, t, ys), zs),
        List.append(&2, A, t, List.append(&2, A, ys, zs)),
        ETP.append_assoc(A, t, ys, zs))

def ETP.spec_ref_exprs(fns: List<&2, U32>) -> List<&2, List<&2, Sx.Wasm.Instr>>:
  match fns:
    case Nil{}:
      []
    case Con{fn_idx, rest}:
      Con{[Sx.Wasm.Instr.ref_func{fn_idx}], ETP.spec_ref_exprs(rest)}

# Theorem 1: `[0xD2] ++ uleb(fn_idx) ++ [0x0B] ++ rest` decodes to `[ref.func fn_idx]`
def ETP.ref_func_expr_round(+f: Nat, +fn_idx: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.expr(2n+f,
     Con{Em.Emit.b(210), List.append(&2, Word(8n), Em.Emit.uleb(fn_idx), Con{Em.Emit.b(11), rest})}) ==
   Some{Dc.Wasm.Decoded{[Sx.Wasm.Instr.ref_func{fn_idx}], rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(fn_idx), Con{Em.Emit.b(11), rest})),
    Some{Dc.Wasm.Decoded{fn_idx, Con{Em.Emit.b(11), rest}}},
    WEP.WEP.uleb_round(fn_idx, Con{Em.Emit.b(11), rest})) :
    {Dc.Wasm.decode.instrs.then(
       Dc.Wasm.decode.bind(U32, Dc.Wasm.Token, _, i => r => Some{Dc.Wasm.Decoded{Dc.Wasm.Token.instr{Sx.Wasm.Instr.ref_func{i}}, r}}),
       [], [], r => ys => st2 => Dc.Wasm.decode.instrs.go(1n+f, r, ys, st2)) ==
     Some{Dc.Wasm.Decoded{[Sx.Wasm.Instr.ref_func{fn_idx}], rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>}
  {==}

# Theorem 2: `EmitTable.ref_func_exprs(fns)` decodes cleanly via `Wasm.decode.items`
def ETP.ref_func_exprs_round(
  +f: Nat, fns: List<&2, U32>, +rest: List<&2, Word(8n)>
) ->
  {Dc.Wasm.decode.items(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, List.length(&2, U32, fns),
     List.append(&2, Word(8n), ET.EmitTable.ref_func_exprs(fns), rest)) ==
   Some{Dc.Wasm.Decoded{ETP.spec_ref_exprs(fns), rest}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, List<&2, Sx.Wasm.Instr>>>>}:
  match fns:
    case Nil{}:
      {==}
    case Con{+fn_idx, +tail}:
      +tail_bytes = List.append(&2, Word(8n), ET.EmitTable.ref_func_exprs(tail), rest)
      %Equal.sym(List<&2, Word(8n)>,
        List.append(&2, Word(8n), List.append(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.uleb(fn_idx), [Em.Emit.b(11)]), ET.EmitTable.ref_func_exprs(tail)), rest),
        List.append(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.uleb(fn_idx), [Em.Emit.b(11)]), tail_bytes),
        ETP.append_assoc(Word(8n), List.append(&2, Word(8n), Em.Emit.uleb(fn_idx), [Em.Emit.b(11)]), ET.EmitTable.ref_func_exprs(tail), rest)) :
        {Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Instr>, List<&2, List<&2, Sx.Wasm.Instr>>,
           Dc.Wasm.decode.expr(2n+f, Con{Em.Emit.b(210), _}),
           x => r => Dc.Wasm.decode.cons(List<&2, Sx.Wasm.Instr>, x,
             Dc.Wasm.decode.items(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, List.length(&2, U32, tail), r))) ==
         Some{Dc.Wasm.Decoded{Con{[Sx.Wasm.Instr.ref_func{fn_idx}], ETP.spec_ref_exprs(tail)}, rest}}
           : Maybe<&2, Dc.Wasm.Decoded<List<&2, List<&2, Sx.Wasm.Instr>>>>}
      %Equal.sym(List<&2, Word(8n)>,
        List.append(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.uleb(fn_idx), [Em.Emit.b(11)]), tail_bytes),
        List.append(&2, Word(8n), Em.Emit.uleb(fn_idx), Con{Em.Emit.b(11), tail_bytes}),
        ETP.append_assoc(Word(8n), Em.Emit.uleb(fn_idx), [Em.Emit.b(11)], tail_bytes)) :
        {Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Instr>, List<&2, List<&2, Sx.Wasm.Instr>>,
           Dc.Wasm.decode.expr(2n+f, Con{Em.Emit.b(210), _}),
           x => r => Dc.Wasm.decode.cons(List<&2, Sx.Wasm.Instr>, x,
             Dc.Wasm.decode.items(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, List.length(&2, U32, tail), r))) ==
         Some{Dc.Wasm.Decoded{Con{[Sx.Wasm.Instr.ref_func{fn_idx}], ETP.spec_ref_exprs(tail)}, rest}}
           : Maybe<&2, Dc.Wasm.Decoded<List<&2, List<&2, Sx.Wasm.Instr>>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, Sx.Wasm.Instr>>>,
        Dc.Wasm.decode.expr(2n+f, Con{Em.Emit.b(210), List.append(&2, Word(8n), Em.Emit.uleb(fn_idx), Con{Em.Emit.b(11), tail_bytes})}),
        Some{Dc.Wasm.Decoded{[Sx.Wasm.Instr.ref_func{fn_idx}], tail_bytes}},
        ETP.ref_func_expr_round(f, fn_idx, tail_bytes)) :
        {Dc.Wasm.decode.bind(List<&2, Sx.Wasm.Instr>, List<&2, List<&2, Sx.Wasm.Instr>>, _,
           x => r => Dc.Wasm.decode.cons(List<&2, Sx.Wasm.Instr>, x,
             Dc.Wasm.decode.items(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, List.length(&2, U32, tail), r))) ==
         Some{Dc.Wasm.Decoded{Con{[Sx.Wasm.Instr.ref_func{fn_idx}], ETP.spec_ref_exprs(tail)}, rest}}
           : Maybe<&2, Dc.Wasm.Decoded<List<&2, List<&2, Sx.Wasm.Instr>>>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, List<&2, Sx.Wasm.Instr>>>>,
        Dc.Wasm.decode.items(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, List.length(&2, U32, tail), tail_bytes),
        Some{Dc.Wasm.Decoded{ETP.spec_ref_exprs(tail), rest}},
        ETP.ref_func_exprs_round(f, tail, rest)) :
        {Dc.Wasm.decode.cons(List<&2, Sx.Wasm.Instr>, [Sx.Wasm.Instr.ref_func{fn_idx}], _) ==
         Some{Dc.Wasm.Decoded{Con{[Sx.Wasm.Instr.ref_func{fn_idx}], ETP.spec_ref_exprs(tail)}, rest}}
           : Maybe<&2, Dc.Wasm.Decoded<List<&2, List<&2, Sx.Wasm.Instr>>>>}
      {==}

# Theorem 3: Typed `(ref null 4)` table entry `[99, 4, 0] ++ uleb(n) ++ rest` decodes cleanly
def ETP.table_entry_round(+f: Nat, +n: U32, +rest: List<&2, Word(8n)>) ->
  {Dc.Wasm.decode.table(f,
     Con{Em.Emit.b(99), Con{Em.Emit.b(4), Con{Em.Emit.b(0), List.append(&2, Word(8n), Em.Emit.uleb(n), rest)}}}) ==
   Some{Dc.Wasm.Decoded{
     Sx.Wasm.Table{
       Sx.Wasm.Tabletype{
         Sx.Wasm.Addrtype.i32{},
         Sx.Wasm.Limits{Em.Emit.u32_to_w64(n), None{}},
         True{},
         Sx.Wasm.Heaptype.idx{4}
       },
       [Sx.Wasm.Instr.ref_null{Sx.Wasm.Heaptype.idx{4}}]
     },
     rest
   }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Table>>}:
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Word(64n)>>,
    Dc.Wasm.decode.u64(List.append(&2, Word(8n), Em.Emit.uleb(n), rest)),
    Some{Dc.Wasm.Decoded{Em.Emit.u32_to_w64(n), rest}},
    WEP.WEP.uleb_round_u64(n, rest)) :
    {Dc.Wasm.decode.map(Sx.Wasm.Tabletype, Sx.Wasm.Table,
       tt => Dc.Wasm.table.null(tt),
       Dc.Wasm.decode.map(Sx.Wasm.Memtype, Sx.Wasm.Tabletype,
         mt => Dc.Wasm.tabletype.of(Dc.Wasm.Reftype{True{}, Sx.Wasm.Heaptype.idx{4}}, mt),
         Dc.Wasm.decode.bind(Word(64n), Sx.Wasm.Memtype, _,
           min => r => Some{Dc.Wasm.Decoded{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}, r}}))) ==
     Some{Dc.Wasm.Decoded{
       Sx.Wasm.Table{
         Sx.Wasm.Tabletype{
           Sx.Wasm.Addrtype.i32{},
           Sx.Wasm.Limits{Em.Emit.u32_to_w64(n), None{}},
           True{},
           Sx.Wasm.Heaptype.idx{4}
         },
         [Sx.Wasm.Instr.ref_null{Sx.Wasm.Heaptype.idx{4}}]
       },
       rest
     }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Table>>}
  {==}

# Theorem 4: Active flag-6 typed `(ref null 4)` element segment decodes cleanly
def ETP.elem_entry_round(
  +f: Nat, +fns: List<&2, U32>, +rest: List<&2, Word(8n)>,
  hlen: {U32.to_nat(Em.Emit.len(U32, fns)) == List.length(&2, U32, fns) : Nat},
  hhas: {Dc.Wasm.has(List.append(&2, Word(8n), ET.EmitTable.ref_func_exprs(fns), rest), Em.Emit.len(U32, fns)) == True{} : Bool}
) ->
  {Dc.Wasm.decode.elem(2n+f,
     List.append(&2, Word(8n),
       Em.Emit.cat(
         [Em.Emit.b(6), Em.Emit.b(0), Em.Emit.b(65), Em.Emit.b(0), Em.Emit.b(11), Em.Emit.b(99), Em.Emit.b(4)],
         Em.Emit.vec(Em.Emit.len(U32, fns), ET.EmitTable.ref_func_exprs(fns))),
       rest)) ==
   Some{Dc.Wasm.Decoded{
     Sx.Wasm.Elem{
       True{},
       Sx.Wasm.Heaptype.idx{4},
       ETP.spec_ref_exprs(fns),
       Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}
     },
     rest
   }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Elem>>}:
  +n = Em.Emit.len(U32, fns)
  +body_tail = List.append(&2, Word(8n), ET.EmitTable.ref_func_exprs(fns), rest)
  %Equal.sym(List<&2, Word(8n)>,
    List.append(&2, Word(8n), List.append(&2, Word(8n), Em.Emit.uleb(n), ET.EmitTable.ref_func_exprs(fns)), rest),
    List.append(&2, Word(8n), Em.Emit.uleb(n), body_tail),
    ETP.append_assoc(Word(8n), Em.Emit.uleb(n), ET.EmitTable.ref_func_exprs(fns), rest)) :
    {Dc.Wasm.decode.map(List<&2, List<&2, Sx.Wasm.Instr>>, Sx.Wasm.Elem,
       es => Dc.Wasm.elem.of(Dc.Wasm.Reftype{True{}, Sx.Wasm.Heaptype.idx{4}}, es, Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}),
       Dc.Wasm.decode.list(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, _)) ==
     Some{Dc.Wasm.Decoded{
       Sx.Wasm.Elem{True{}, Sx.Wasm.Heaptype.idx{4}, ETP.spec_ref_exprs(fns),
         Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}},
       rest
     }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Elem>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>,
    Dc.Wasm.decode.u32(List.append(&2, Word(8n), Em.Emit.uleb(n), body_tail)),
    Some{Dc.Wasm.Decoded{n, body_tail}},
    WEP.WEP.uleb_round(n, body_tail)) :
    {Dc.Wasm.decode.map(List<&2, List<&2, Sx.Wasm.Instr>>, Sx.Wasm.Elem,
       es => Dc.Wasm.elem.of(Dc.Wasm.Reftype{True{}, Sx.Wasm.Heaptype.idx{4}}, es, Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}),
       Dc.Wasm.decode.bind(Nat, List<&2, List<&2, Sx.Wasm.Instr>>,
         Dc.Wasm.decode.bind(U32, Nat, _, +k => +r => Dc.Wasm.decode.count.if(Dc.Wasm.has(r, k), k, r)),
         k => r => Dc.Wasm.decode.items(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, k, r))) ==
     Some{Dc.Wasm.Decoded{
       Sx.Wasm.Elem{True{}, Sx.Wasm.Heaptype.idx{4}, ETP.spec_ref_exprs(fns),
         Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}},
       rest
     }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Elem>>}
  %Equal.sym(Bool, Dc.Wasm.has(body_tail, n), True{}, hhas) :
    {Dc.Wasm.decode.map(List<&2, List<&2, Sx.Wasm.Instr>>, Sx.Wasm.Elem,
       es => Dc.Wasm.elem.of(Dc.Wasm.Reftype{True{}, Sx.Wasm.Heaptype.idx{4}}, es, Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}),
       Dc.Wasm.decode.bind(Nat, List<&2, List<&2, Sx.Wasm.Instr>>,
         Dc.Wasm.decode.count.if(_, n, body_tail),
         k => r => Dc.Wasm.decode.items(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, k, r))) ==
     Some{Dc.Wasm.Decoded{
       Sx.Wasm.Elem{True{}, Sx.Wasm.Heaptype.idx{4}, ETP.spec_ref_exprs(fns),
         Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}},
       rest
     }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Elem>>}
  %Equal.sym(Nat, U32.to_nat(n), List.length(&2, U32, fns), hlen) :
    {Dc.Wasm.decode.map(List<&2, List<&2, Sx.Wasm.Instr>>, Sx.Wasm.Elem,
       es => Dc.Wasm.elem.of(Dc.Wasm.Reftype{True{}, Sx.Wasm.Heaptype.idx{4}}, es, Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}),
       Dc.Wasm.decode.items(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, _, body_tail)) ==
     Some{Dc.Wasm.Decoded{
       Sx.Wasm.Elem{True{}, Sx.Wasm.Heaptype.idx{4}, ETP.spec_ref_exprs(fns),
         Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}},
       rest
     }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Elem>>}
  %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<List<&2, List<&2, Sx.Wasm.Instr>>>>,
    Dc.Wasm.decode.items(~List<&2, Sx.Wasm.Instr>, ~Dc.Wasm.decode.expr, 2n+f, List.length(&2, U32, fns), body_tail),
    Some{Dc.Wasm.Decoded{ETP.spec_ref_exprs(fns), rest}},
    ETP.ref_func_exprs_round(f, fns, rest)) :
    {Dc.Wasm.decode.map(List<&2, List<&2, Sx.Wasm.Instr>>, Sx.Wasm.Elem,
       es => Dc.Wasm.elem.of(Dc.Wasm.Reftype{True{}, Sx.Wasm.Heaptype.idx{4}}, es, Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}),
       _) ==
     Some{Dc.Wasm.Decoded{
       Sx.Wasm.Elem{True{}, Sx.Wasm.Heaptype.idx{4}, ETP.spec_ref_exprs(fns),
         Sx.Wasm.Mode.active{0, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{0}}]}},
       rest
     }} : Maybe<&2, Dc.Wasm.Decoded<Sx.Wasm.Elem>>}
  {==}
