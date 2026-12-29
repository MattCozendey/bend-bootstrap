(* Cut
   ===

   cut.exe x.wast x.facts: the binary script of the test script x.wast, as
   wasm -d x.wast -o x.bin.wast writes it, but a module that a command
   defines in the binary format keeps its own bytes, which wasm -d would
   encode again. For each command of the binary script that defines a module,
   x.facts says (by the command's index in the binary script, which drops the
   quoted modules of assert_malformed):
     (outside i "why" ...): why the module is outside the subset of the Bend
       version of WASM (README 1.6), if it is: "imports", which the host of
       README 3.1 does not give, or "Wasm GC", its types and instructions;
     (pure i "name" ...): the exports of the module's functions that change
       nothing in its instance (pure_exports).
   WasmTests.lean reads them. It uses the spec's own parser, syntax, encoder
   and printer (convert.ts builds it with them). *)

open Types
open Ast
open Source

(* the abstract heap types of Wasm GC *)
let is_gc_heaptype = function
  | AnyHT | NoneHT | EqHT | I31HT | StructHT | ArrayHT -> true
  | _ -> false

let is_gc_valtype = function
  | RefT (_, ht) -> is_gc_heaptype ht
  | _ -> false

(* a type outside Wasm GC is a final function type with no supertype, alone
   in its recursion group, of value types outside Wasm GC *)
let is_gc_type (t : type_) =
  match t.it with
  | RecT [SubT (Final, [], FuncT (ins, outs))] ->
    List.exists is_gc_valtype ins || List.exists is_gc_valtype outs
  | _ -> true

let is_gc_blocktype = function
  | ValBlockType (Some t) -> is_gc_valtype t
  | ValBlockType None | VarBlockType _ -> false

(* an instruction of Wasm GC, of a type of Wasm GC, or that holds one *)
let rec is_gc_instr (e : instr) =
  match e.it with
  | Block (bt, es) | Loop (bt, es) | TryTable (bt, _, es) ->
    is_gc_blocktype bt || List.exists is_gc_instr es
  | If (bt, es1, es2) ->
    is_gc_blocktype bt || List.exists is_gc_instr es1 || List.exists is_gc_instr es2
  | Select (Some ts) -> List.exists is_gc_valtype ts
  | RefNull ht -> is_gc_heaptype ht
  | BrOnCast _ | BrOnCastFail _ | RefTest _ | RefCast _ | RefEq | RefI31 | I31Get _
  | StructNew _ | StructGet _ | StructSet _ | ArrayNew _ | ArrayNewFixed _
  | ArrayNewData _ | ArrayNewElem _ | ArrayGet _ | ArraySet _ | ArrayLen | ArrayCopy _
  | ArrayFill _ | ArrayInitData _ | ArrayInitElem _ | ExternConvert _ -> true
  | _ -> false

let is_gc_const (c : const) = List.exists is_gc_instr c.it

let is_gc_mode (mode : segmentmode) =
  match mode.it with
  | Active (_, c) -> is_gc_const c
  | Passive | Declarative -> false

(* a module that uses Wasm GC: in its types, the types of its locals,
   globals, tables and element segments, or its instructions *)
let is_gc (m : module_) =
  let m' = m.it in
  List.exists is_gc_type m'.types
  || List.exists (fun (f : func) ->
      let Func (_, ls, body) = f.it in
      List.exists (fun (l : local) -> let Local t = l.it in is_gc_valtype t) ls
      || List.exists is_gc_instr body) m'.funcs
  || List.exists (fun (g : global) ->
      let Global (GlobalT (_, t), c) = g.it in is_gc_valtype t || is_gc_const c) m'.globals
  || List.exists (fun (t : table) ->
      let Table (TableT (_, _, rt), c) = t.it in is_gc_valtype (RefT rt) || is_gc_const c)
    m'.tables
  || List.exists (fun (e : elem) ->
      let Elem (rt, cs, mode) = e.it in
      is_gc_valtype (RefT rt) || List.exists is_gc_const cs || is_gc_mode mode) m'.elems
  || List.exists (fun (d : data) -> let Data (_, mode) = d.it in is_gc_mode mode) m'.datas

(* why a module is outside the subset *)
let module_why (m : module_) =
  (if m.it.imports <> [] then ["imports"] else []) @ (if is_gc m then ["Wasm GC"] else [])

(* an instruction that changes nothing that an instance holds: it writes no
   memory, table, global or segment, and calls only functions i that are
   pure i, or through a table or a reference only when the functions that it
   may call are (indirect); any instruction not listed here counts as a
   change *)
let rec instrs_pure pure indirect es = List.for_all (instr_pure pure indirect) es

and instr_pure pure indirect (e : instr) =
  match e.it with
  | Block (_, es) | Loop (_, es) | TryTable (_, _, es) -> instrs_pure pure indirect es
  | If (_, es1, es2) -> instrs_pure pure indirect es1 && instrs_pure pure indirect es2
  | Call x | ReturnCall x -> pure (Int32.to_int x.it)
  | CallIndirect _ | ReturnCallIndirect _ | CallRef _ | ReturnCallRef _ -> indirect
  | Unreachable | Nop | Drop | Select _ | Br _ | BrIf _ | BrTable _ | BrOnNull _
  | BrOnNonNull _ | Return | Throw _ | ThrowRef | LocalGet _ | LocalSet _ | LocalTee _
  | GlobalGet _ | TableGet _ | TableSize _ | Load _ | VecLoad _ | VecLoadLane _
  | MemorySize _ | RefNull _ | RefFunc _ | RefIsNull | RefAsNonNull | Const _ | Test _
  | Compare _ | Unary _ | Binary _ | Convert _ | VecConst _ | VecTest _ | VecCompare _
  | VecUnary _ | VecBinary _ | VecTernary _ | VecConvert _ | VecShift _ | VecBitmask _
  | VecTestBits _ | VecUnaryBits _ | VecBinaryBits _ | VecTernaryBits _ | VecSplat _
  | VecExtract _ | VecReplace _ -> true
  | _ -> false

(* the functions whose references the module takes (ref.func, which element
   segments are made of too): only these can be in a table that the module
   does not export, or be called through a reference *)
let referenced (m : module_) =
  let rec refs es = List.concat_map (fun (e : instr) ->
      match e.it with
      | RefFunc x -> [Int32.to_int x.it]
      | Block (_, es) | Loop (_, es) | TryTable (_, _, es) -> refs es
      | If (_, es1, es2) -> refs es1 @ refs es2
      | _ -> []) es in
  let const (c : const) = refs c.it in
  List.concat
    [ List.concat_map (fun (f : func) -> let Func (_, _, body) = f.it in refs body) m.it.funcs;
      List.concat_map (fun (g : global) -> let Global (_, c) = g.it in const c) m.it.globals;
      List.concat_map (fun (t : table) -> let Table (_, c) = t.it in const c) m.it.tables;
      List.concat_map (fun (e : elem) ->
          let Elem (_, cs, mode) = e.it in
          List.concat_map const cs @ (match mode.it with Active (_, c) -> const c | _ -> []))
        m.it.elems ]

(* the exports of the functions of a module that change nothing in its
   instance: an action on one that the model does not run to its end leaves
   the instance as the script expects (WasmTests.lean). A function is pure
   when its body is, with the functions it calls; a module with imports has
   none, as its imports could do anything, and a call through a table that
   the module exports may call anything *)
let pure_exports (m : module_) : name list =
  if m.it.imports <> [] then [] else
  let fs = Array.of_list m.it.funcs in
  let pure = Array.make (Array.length fs) true in
  let is_pure j = j < Array.length fs && pure.(j) in
  let exported_table = List.exists (fun (e : export) ->
      let Export (_, xx) = e.it in match xx.it with TableX _ -> true | _ -> false) m.it.exports in
  let refs = referenced m in
  let changed = ref true in
  while !changed do
    changed := false;
    let indirect = not exported_table && List.for_all is_pure refs in
    Array.iteri (fun i (f : func) ->
        let Func (_, _, body) = f.it in
        if pure.(i) && not (instrs_pure is_pure indirect body) then begin
          pure.(i) <- false;
          changed := true
        end) fs
  done;
  List.filter_map (fun (e : export) ->
      let Export (n, xx) = e.it in
      match xx.it with
      | FuncX x when pure.(Int32.to_int x.it) -> Some n
      | _ -> None) m.it.exports

(* the module that a definition defines; None when it is malformed *)
let rec module_of (def : Script.definition) =
  try
    match def.it with
    | Script.Textual (m, _) -> Some m
    | Script.Encoded (name, bs) -> Some (Decode.decode name bs.it)
    | Script.Quoted (_, s) -> module_of (snd (Parse.Module.parse_string ~offset:s.at s.it))
  with Decode.Code _ | Parse.Syntax _ -> None

(* a string of the binary script: each of its bytes escaped *)
let quoted (s : string) =
  "\"" ^ String.concat ""
    (List.map (fun c -> Printf.sprintf "\\%02x" (Char.code c)) (List.of_seq (String.to_seq s)))
  ^ "\""

(* a line of x.facts: its kind, the command's index, then the names (escaped)
   and the reasons (as they are: ASCII, with no quote or backslash) *)
let line oc kind i names whys =
  Printf.fprintf oc "(%s %d%s%s)\n" kind i
    (String.concat "" (List.map (fun n -> " " ^ quoted (Utf8.encode n)) names))
    (String.concat "" (List.map (fun w -> " \"" ^ w ^ "\"") whys))

(* the facts of the module of def, which the binary script's i-th command
   defines *)
let facts oc i (def : Script.definition) =
  Option.iter (fun m ->
      let why = module_why m in
      if why <> [] then line oc "outside" i [] why;
      line oc "pure" i (pure_exports m) [])
    (module_of def)

(* the commands of the binary script for the command c: a module of the
   binary format with its own bytes, as wasm -d prints a module definition *)
let print (c : Script.command) =
  match c.it with
  | Script.Module (x, {it = Script.Encoded (_, bs); _}) ->
    let var = match x with
      | None -> ""
      | Some x when String.for_all (fun c -> Lib.Char.is_alphanum_ascii c || c = '_') x.it ->
        " $" ^ x.it
      | Some x -> " $" ^ Arrange.name (Utf8.decode x.it) in
    [Sexpr.Node ("module definition" ^ var ^ " binary", Arrange.break_bytes bs.it)]
  | _ -> Arrange.script `Binary [c]

let () =
  set_binary_mode_out stdout true;
  let scr = Parse.Script.parse_file Sys.argv.(1) in
  let oc = open_out_bin Sys.argv.(2) in
  let printed = List.map (fun c -> (c, print c)) scr in
  ignore (List.fold_left (fun i ((c : Script.command), ss) ->
      (match c.it, ss with
       | Script.Module (_, def), [_] -> facts oc i def
       | _ -> ());
      i + List.length ss) 0 printed);
  close_out oc;
  List.iter (fun (_, ss) -> List.iter (Sexpr.output stdout 80) ss) printed
