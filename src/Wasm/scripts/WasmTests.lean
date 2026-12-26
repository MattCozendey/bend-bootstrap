import Interpreter.Run
import Shared.DataForm
import Shared.Script

-- WasmTests
-- =========
--
-- A test of kind b (bend2 skill): the Bend version of WASM (the section Wasm of
-- src/Wasm/impl.bend) against the official WebAssembly
-- tests of src/Wasm/tests (README 3.1), run by the Lean interpreter that the
-- plan trusts (src/Interpreter/Run.lean), not by the TypeScript compiler.
--
--   bend src/Wasm/impl.bend -o <file.bendtt>
--   BOOK=<file.bendtt> TESTS=src/Wasm/tests/bin ONLY=<test>,... \
--     [THREADS=n] [PRIOR=<old file.log>] [JOBS=<file>] OUT=<file.log> \
--     lake lean src/Wasm/scripts/WasmTests.lean
--
-- With RUNNER=<file.wasm> in place of BOOK, the compiled model gives what the model gives
-- (src/Wasm/tests/model.ts writes the module, and runner.ts runs it, with the bun at BUN), and the
-- rest is the same. That rests on the laws of src/main.wasm, which speak of the model that they
-- were proven with.
--
-- THREADS threads (default 1) take the scripts from one queue, slowest first by
-- the times of an earlier OUT at PRIOR (scripts it does not time first, then
-- by name); the counts are the same for any THREADS.
--
-- A job is a line of a script's file name and the file of its record, separated by a tab. A
-- script with a record there does not run: the record gives what its run gave (St.record).
-- One without it runs, and leaves its record when no assertion failed or ran out of fuel. Who
-- names the files answers for them: a name must change with all that the run reads.
--
-- It runs each command of a binary script (spec interpreter README: Binary
-- Scripts) as the spec's harness does, and counts each assertion as passed,
-- failed, unsupported (the module or the values leave the subset, or an
-- earlier action left the instance in a state that the script does not
-- expect: St.after) or not done (the model's fuel ran out). It reads x.facts
-- next to each x.bin.wast (cut.ml), which says why a module is outside the
-- subset. assert_invalid and assert_malformed pass only when the model
-- refuses the module: it may never accept a module that the spec rejects. A
-- command that instantiates a module fails when the model does not, unless
-- the module is outside the subset: the spec's harness stops there. Each
-- unsupported assertion has a cause, which the lines UNSUPPORTED n: cause
-- count: cut.ml's reason, or why the model or this harness does not run it.
-- The engine of each run (Wasm.Engine) chooses with bits all False, or with
-- BITS=1 its first 100000 bits True (past them, False), so that the other
-- choice of each is tested too: where the spec leaves a value open, a result
-- pattern says which values it allows.
--
-- With FORMS=<file>, what the program src/Compiler/tests/forms.bend gives, it
-- also writes a line FORMS: the forms that the compiler emits and that no
-- passing assertion runs (README 3.1), which must be none. They are
-- the forms of the instructions, of the module's parts and of their encodings
-- (Forms) in the modules of that file (compilerModules), where an LEB128 whose
-- value the program decides (decided) takes each width that one of 32 bits can
-- have; a passing assertion runs those of its module and of the function that
-- it invokes.

open Quan Term

-- S-expressions
-- -------------

inductive Sexp where
  | atom : String → Sexp
  | str : List UInt8 → Sexp
  | list : List Sexp → Sexp
  deriving Inhabited

partial def Sexp.show : Sexp → String
  | .atom a => a
  | .str bs => "\"" ++ String.join (bs.map fun b => s!"\\{String.ofList (Nat.toDigits 16 b.toNat)}") ++ "\""
  | .list xs => "(" ++ " ".intercalate (xs.map Sexp.show) ++ ")"

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

-- the UTF-8 bytes of the code point c
def utf8 (c : Nat) : List UInt8 := (String.singleton (Char.ofNat c)).toUTF8.toList

-- the bytes of a string's body, up to its closing quote, and the rest
partial def strBody (cs : List Char) (acc : Array UInt8) : Except String (List UInt8 × List Char) :=
  match cs with
  | [] => .error "unclosed string"
  | '"' :: rest => .ok (acc.toList, rest)
  | '\\' :: 'n' :: rest => strBody rest (acc.push 10)
  | '\\' :: 't' :: rest => strBody rest (acc.push 9)
  | '\\' :: 'r' :: rest => strBody rest (acc.push 13)
  | '\\' :: '\\' :: rest => strBody rest (acc.push 92)
  | '\\' :: '\'' :: rest => strBody rest (acc.push 39)
  | '\\' :: '"' :: rest => strBody rest (acc.push 34)
  | '\\' :: 'u' :: '{' :: rest =>
    let digits := rest.takeWhile (· ≠ '}')
    let v := digits.foldl (fun n c => n * 16 + (hexVal c).getD 0) 0
    strBody ((rest.dropWhile (· ≠ '}')).drop 1) (acc ++ (utf8 v).toArray)
  | '\\' :: a :: b :: rest =>
    match hexVal a, hexVal b with
    | some x, some y => strBody rest (acc.push (x * 16 + y).toUInt8)
    | _, _ => .error s!"bad escape \\{a}{b}"
  | c :: rest => strBody rest (acc ++ (utf8 c.toNat).toArray)

def isAtomChar (c : Char) : Bool := !(c.isWhitespace || c == '(' || c == ')' || c == '"' || c == ';')

-- the characters after a block comment (; ... ;), which may nest
partial def skipBlock (cs : List Char) (depth : Nat) : List Char :=
  match cs with
  | [] => []
  | ';' :: ')' :: rest => if depth = 0 then rest else skipBlock rest (depth - 1)
  | '(' :: ';' :: rest => skipBlock rest (depth + 1)
  | _ :: rest => skipBlock rest depth

-- the S-expressions of cs, up to a closing parenthesis (when inner) or the end
partial def parseSeq (cs : List Char) (inner : Bool) (acc : Array Sexp) :
    Except String (List Sexp × List Char) :=
  match cs with
  | [] => if inner then .error "unclosed (" else .ok (acc.toList, [])
  | ';' :: ';' :: rest => parseSeq (rest.dropWhile (· ≠ '\n')) inner acc
  | '(' :: ';' :: rest => parseSeq (skipBlock rest 0) inner acc
  | ')' :: rest => if inner then .ok (acc.toList, rest) else .error "unexpected )"
  | '(' :: rest => do
    let (xs, rest) ← parseSeq rest true #[]
    parseSeq rest inner (acc.push (.list xs))
  | '"' :: rest => do
    let (bs, rest) ← strBody rest #[]
    parseSeq rest inner (acc.push (.str bs))
  | c :: rest =>
    if c.isWhitespace then parseSeq rest inner acc
    else
      let a := (c :: rest).takeWhile isAtomChar
      parseSeq ((c :: rest).dropWhile isAtomChar) inner (acc.push (.atom (String.ofList a)))

-- Values
-- ------

-- a U32, as Base's U32
def u32 (v : Nat) : Term := ctor "U32" [bits 32 v]

-- the constructor and fields of a value in the `bend -o` form (Shared/Bytes.lean)
partial def unctor : Term → Option (String × List Term)
  | Tup Q1 (Lab k) rest =>
    let rec fields : Term → Option (List Term)
      | Lab "()" => some []
      | Tup Q1 x r => (fields r).map (x :: ·)
      | _ => none
    (fields rest).map (k, ·)
  | _ => none

def unU32 (t : Term) : Option Nat :=
  match unctor t with
  | some ("U32", [w]) => unbits 32 w
  | _ => none

partial def unlist (t : Term) : Option (List Term) :=
  match unctor t with
  | some ("Nil", []) => some []
  | some ("Con", [x, xs]) => (unlist xs).map (x :: ·)
  | _ => none

-- a name of the book without the prefix of its file: bend -o writes the def
-- k of a file f that the entry file imports as f_3a_k
def bare (k : String) : String := ((k.splitOn "_3a_").getLast?).getD k

-- a value of WASM (Wasm.Value): a number or a vector, by its type and its
-- bits; or a reference: null, to a function, to an exception, or to the
-- external value of the address a
inductive Val where
  | num (t : String) (bits : Nat)
  | null | func | exn
  | extern (a : Nat)
  deriving BEq

def Val.show : Val → String
  | .num t b => s!"({t}.const 0x{String.ofList (Nat.toDigits 16 b)})"
  | .null => "(ref.null)"
  | .func => "(ref.func)"
  | .exn => "(ref.exn)"
  | .extern a => s!"(ref.extern {a})"

-- the value of a term of Wasm.Value
def unval (t : Term) : Option Val :=
  match unctor t with
  | some (k, [x]) =>
    match bare k with
    | "Wasm.Value.i32" => (unU32 x).map (.num "i32")
    | "Wasm.Value.i64" => (unbits 64 x).map (.num "i64")
    | "Wasm.Value.f32" => (unbits 32 x).map (.num "f32")
    | "Wasm.Value.f64" => (unbits 64 x).map (.num "f64")
    | "Wasm.Value.v128" => (unbits 128 x).map (.num "v128")
    | "Wasm.Value.null" => some .null
    | "Wasm.Value.func" => some .func
    | "Wasm.Value.exn" => some .exn
    | "Wasm.Value.extern" => (unU32 x).map .extern
    | _ => none
  | _ => none

-- the sign of a literal's characters, and the characters after it
def sign : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | '+' :: cs => (false, cs)
  | cs => (false, cs)

-- the number that the digits ds of the base b write, with _ between digits
def digits (b : Nat) (ds : List Char) : Option Nat :=
  let ds := ds.filter (· ≠ '_')
  if ds.isEmpty then none else
    ds.foldlM (fun n c => (hexVal c).bind fun d => if d < b then some (n * b + d) else none) 0

-- the bits of an integer literal of n bits: hex or decimal, maybe negative
def intLit (n : Nat) (s : String) : Option Nat :=
  let (neg, cs) := sign s.toList
  let v := match cs with
    | '0' :: 'x' :: ds => digits 16 ds
    | ds => digits 10 ds
  v.map fun v => if neg then (2 ^ n - v % 2 ^ n) % 2 ^ n else v % 2 ^ n

-- m · 2^k, when it is a whole number
def shift (m : Nat) (k : Int) : Option Nat :=
  if 0 ≤ k then some (m * 2 ^ k.toNat)
  else if m % 2 ^ (-k).toNat = 0 then some (m / 2 ^ (-k).toNat) else none

-- the bits of a float of e exponent bits and m fraction bits (spec 4.3.3)
-- whose sign bit is s and whose value is v · 2^x, when one is exactly that
def floatBits (e m s v : Nat) (x : Int) : Option Nat :=
  let bias : Int := 2 ^ (e - 1) - 1
  let top : Int := x + Nat.log2 v
  if v = 0 then some s
  else if bias < top then none
  else if 1 - bias ≤ top then
    (shift v ((m : Int) - Nat.log2 v)).map fun f => s + (top + bias).toNat * 2 ^ m + (f - 2 ^ m)
  else (shift v (x - (1 - bias - m))).map (s + ·)

-- the bits of a float literal of e exponent bits and m fraction bits, as the
-- binary scripts print it (inf, nan:0x payload, or a hex float, maybe
-- negative), or nan, whose payload is canonical
def floatLit (e m : Nat) (str : String) : Option Nat :=
  let (neg, cs) := sign str.toList
  let s := if neg then 2 ^ (e + m) else 0
  let inf := (2 ^ e - 1) * 2 ^ m
  match cs with
  | ['i', 'n', 'f'] => some (s + inf)
  | ['n', 'a', 'n'] => some (s + inf + 2 ^ (m - 1))
  | 'n' :: 'a' :: 'n' :: ':' :: '0' :: 'x' :: ds =>
    (digits 16 ds).bind fun p => if 0 < p ∧ p < 2 ^ m then some (s + inf + p) else none
  | '0' :: 'x' :: ds =>
    let (mant, ex) := ds.span (· ≠ 'p')
    let (whole, frac) := mant.span (· ≠ '.')
    let frac := (frac.drop 1).filter (· ≠ '_')
    match ex with
    | 'p' :: ex => do
      let (eneg, ecs) := sign ex
      let k ← digits 10 ecs
      let v ← digits 16 (whole ++ frac)
      floatBits e m s v ((if eneg then -(k : Int) else k) - 4 * frac.length)
    | _ => none
  | _ => none

-- a float's exponent and fraction bits, by its bits
def floatFormat (w : Nat) : Nat × Nat := if w = 32 then (8, 23) else (11, 52)

-- the bits of a literal of a number of w bits, a float or not
def numLit (w : Nat) (float : Bool) (s : String) : Option Nat :=
  if float then let (e, m) := floatFormat w; floatLit e m s else intLit w s

-- a number type's bits, and whether it is a float
def numtype : String → Option (Nat × Bool)
  | "i32" => some (32, false)
  | "i64" => some (64, false)
  | "f32" => some (32, true)
  | "f64" => some (64, true)
  | _ => none

-- a vector shape's lanes: their bits, and whether they are floats
def shape : String → Option (Nat × Bool)
  | "i8x16" => some (8, false)
  | "i16x8" => some (16, false)
  | "i32x4" => some (32, false)
  | "i64x2" => some (64, false)
  | "f32x4" => some (32, true)
  | "f64x2" => some (64, true)
  | _ => none

-- the atoms of a vector's lanes, of the shape sh: their pieces, each of w bits,
-- of 128 bits
def lanesOf (sh : String) (ls : List Sexp) (lane : Nat → Bool → String → Option α) :
    Option (Nat × List α) := do
  let (w, float) ← shape sh
  let xs ← ls.mapM fun l => match l with
    | .atom a => lane w float a
    | _ => none
  if xs.length * w = 128 then some (w, xs) else none

-- whether the bits b of a float of e exponent bits and m fraction bits are a
-- NaN that nan:canonical (canonical) or nan:arithmetic allows (spec 4.3.3):
-- of any sign, with the canonical payload, or with its top bit set
def isNan (e m : Nat) (canonical : Bool) (b : Nat) : Bool :=
  let q := (2 ^ e - 1) * 2 ^ m + 2 ^ (m - 1)
  let x := b % 2 ^ (e + m)
  if canonical then x == q else x &&& q == q

-- the bits of a number of w bits, a float or not, that the pattern s holds
-- for: nan:canonical, nan:arithmetic, or a literal
def numPat (w : Nat) (float : Bool) (s : String) : Option (Nat → Bool) :=
  let (e, m) := floatFormat w
  match s, float with
  | "nan:canonical", true => some (isNan e m true)
  | "nan:arithmetic", true => some (isNan e m false)
  | _, _ => (numLit w float s).map fun v b => b % 2 ^ w == v

-- the values that a result pattern of a binary script holds for (the spec's
-- harness: assert_result), or why the harness does not read it
partial def resultPat (p : Sexp) : Except String (Val → Bool) :=
  let unread : Except String (Val → Bool) := .error "result patterns of another kind"
  match p with
  | .list (.atom "either" :: ps) => do
    let fs ← ps.mapM resultPat
    pure fun v => fs.any (· v)
  | .list [.atom k, .atom s] =>
    match (k.splitOn ".").head?.bind numtype, k.endsWith ".const" with
    | some (w, float), true =>
      match numPat w float s with
      | some f => .ok fun v => match v with
        | .num t b => t ++ ".const" == k && f b
        | _ => false
      | none => unread
    | _, _ =>
      match k, s.toNat? with
      | "ref.extern", some a => .ok (· == .extern a)
      | "ref.null", _ => .ok (· == .null)
      | "ref.host", _ => .error "Wasm GC"
      | _, _ => unread
  | .list (.atom "v128.const" :: .atom sh :: ls) =>
    match lanesOf sh ls numPat with
    | some (w, fs) => .ok fun v => match v with
      | .num "v128" b => (List.range fs.length).zip fs |>.all fun (i, f) => f (b / 2 ^ (i * w) % 2 ^ w)
      | _ => false
    | none => unread
  | .list [.atom "ref.null"] => .ok (· == .null)
  | .list [.atom "ref.func"] => .ok (· == .func)
  | .list [.atom "ref.exn"] => .ok (· == .exn)
  | .list [.atom "ref.extern"] => .ok fun v => match v with
    | .num _ _ => false
    | _ => true
  | .list [.atom k] =>
    if ["ref.any", "ref.eq", "ref.i31", "ref.struct", "ref.array", "ref.none"].contains k then
      .error "Wasm GC"
    else unread
  | _ => unread

-- Running
-- -------

-- an instance of the model: its term (Wasm.Instance), or its number in the session of the compiled
-- model
inductive Handle where
  | term (t : Term)
  | num (n : Nat)
  deriving Inhabited

-- the process of the compiled model (src/Wasm/tests/runner.ts): its stdin and its stdout
structure Runner where
  input : IO.FS.Handle
  output : IO.FS.Handle

structure Cfg where
  -- when it is set, the compiled model gives what the model gives, and no term runs
  runner : Option Runner := none
  B : Book
  -- the model's fuel: each run's variable 0 (stepsWith)
  fuel : Term
  engine : Term
  -- the names in the book of the model's defs that the harness uses
  names : List (String × String)
  -- the type of the engine's answers to calls (Wasm.Engine's calls)
  calls : Term
  -- whether the engine's first bits are True (BITS)
  choices : Bool

-- the name in the book of the model's def k
def Cfg.name (c : Cfg) (k : String) : String := (c.names.lookup k).getD k

-- the term of Wasm.Value's constructor k with the fields fs
def Cfg.value (c : Cfg) (k : String) (fs : List Term) : Term := ctor s!"{c.name "Wasm.Value"}.{k}" fs

-- the term of a null reference of the heap type ht, as a binary script
-- prints it, or why the model does not take it
def Cfg.null (c : Cfg) (ht : String) : Except String Term :=
  let heap (k : String) (fs : List Term) := ctor s!"{c.name "Wasm.Heaptype"}.{k}" fs
  if ["func", "nofunc", "extern", "noextern", "exn", "noexn"].contains ht then
    .ok (c.value "null" [heap ht []])
  else if ["any", "none", "eq", "i31", "struct", "array"].contains ht then .error "Wasm GC"
  else match ht.toNat? with
    | some x => .ok (c.value "null" [heap "idx" [u32 x]])
    | none => .error "literals of another kind"

-- the term of a literal of a binary script (Wasm.Value), or why the model
-- does not take it; the harness gives an external value (ref.extern n) the
-- address n
def Cfg.literal (c : Cfg) (e : Sexp) : Except String Term :=
  let lit (v : Option Nat) (f : Nat → Term) : Except String Term :=
    match v with
    | some v => .ok (f v)
    | none => .error "literals of another kind"
  match e with
  | .list [.atom "i32.const", .atom n] => lit (intLit 32 n) fun v => c.value "i32" [u32 v]
  | .list [.atom "i64.const", .atom n] => lit (intLit 64 n) fun v => c.value "i64" [bits 64 v]
  | .list [.atom "f32.const", .atom n] => lit (floatLit 8 23 n) fun v => c.value "f32" [bits 32 v]
  | .list [.atom "f64.const", .atom n] => lit (floatLit 11 52 n) fun v => c.value "f64" [bits 64 v]
  | .list (.atom "v128.const" :: .atom sh :: ls) =>
    lit ((lanesOf sh ls numLit).map fun (w, xs) => xs.foldr (fun x v => x + 2 ^ w * v) 0)
      fun v => c.value "v128" [bits 128 v]
  | .list [.atom "ref.null", .atom ht] => c.null ht
  | .list [.atom "ref.extern", .atom n] => lit n.toNat? fun a => c.value "extern" [u32 a]
  | .list [.atom "ref.host", _] => .error "Wasm GC"
  | _ => .error "literals of another kind"

-- the value that t runs to, by the trusted interpreter
def evalTerm (c : Cfg) (t : Term) : Option Term :=
  let (v, _) := stepsWith c.B 40000000000 t c.fuel 0
  if value c.B v then some v else none

-- the constructor of the value that t runs to, without its file's prefix
def Cfg.eval (c : Cfg) (t : Term) : Option (String × List Term) :=
  ((evalTerm c t).bind unctor).map fun (k, fs) => (bare k, fs)

-- the types of the fields of the record type k of the book (its arms' one
-- constructor)
def fieldTypes (B : Book) (k : String) : Option (List Term) := do
  let d ← B.get s!"{k}.arms"
  let Mat _ body Efq := d.v | none
  let rec go : Term → List Term
    | Sig _ a b => a :: go b
    | _ => []
  pure (go body)

-- t, a value of the type ty, with each part of the type calls in it, through
-- the fields of records, replaced by cs; and how many it replaced
partial def replaceCalls (B : Book) (calls cs ty t : Term) : Term × Nat :=
  if ty == calls then (cs, 1) else
  match ty, unctor t with
  | Ref k, some (l, fs) =>
    match fieldTypes B k with
    | some ts =>
      if ts.length != fs.length then (t, 0) else
      let rs := (ts.zip fs).map fun (ty, f) => replaceCalls B calls cs ty f
      (ctor l (rs.map (·.1)), (rs.map (·.2)).sum)
    | none => (t, 0)
  | _, _ => (t, 0)

-- the instance i with the engine's answers cs to the calls after it, when it
-- holds them in one place
def Cfg.withCalls (c : Cfg) (i : Handle) (cs : Term) : Option Handle :=
  match i with
  | .term t =>
    match replaceCalls c.B c.calls cs (Ref (c.name "Wasm.Instance")) t with
    | (t, 1) => some (.term t)
    | _ => none
  -- the session does it itself (runner.bend: Instance.answer, Instance.granted)
  | .num n => some (.num n)

-- The compiled model
-- ------------------
--
-- The bytes of an action and of what the session gives for it (src/Wasm/tests/runner.bend).

-- the k low bytes of n, the lowest first
def bytesLE (k n : Nat) : List UInt8 := (List.range k).map fun i => (n / 256 ^ i).toUInt8

def unbytesLE (bs : List UInt8) : Nat := bs.foldr (fun b n => b.toNat + 256 * n) 0

partial def readExact (h : IO.FS.Handle) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size == n then return acc
  let bs ← h.read (n - acc.size).toUSize
  if bs.isEmpty then throw (IO.userError "the runner of the compiled model stopped")
  readExact h n (acc ++ bs)

-- what the session gives for the action
def Runner.ask (r : Runner) (action : List UInt8) : IO (List UInt8) := do
  r.input.write ⟨(bytesLE 4 action.length ++ action).toArray⟩
  r.input.flush
  let size ← readExact r.output 4
  return (← readExact r.output (unbytesLE size.toList)).toList

-- the kinds of the values, by their byte: the constructor, and how many bytes its number has
def kinds : List (String × Nat) :=
  [("i32", 4), ("i64", 8), ("f32", 4), ("f64", 8), ("v128", 16), ("func", 4), ("exn", 4), ("extern", 4)]

-- the heap types of nulls, by their byte
def heaps : List String := ["func", "nofunc", "extern", "noextern", "exn", "noexn"]

-- the 17 bytes of the argument t (Wasm.Value): its kind, its bytes, and zeros after them
def argBytes (t : Term) : Option (List UInt8) := do
  let (k, [x]) ← unctor t | none
  let k := (k.splitOn "Wasm.Value.").getLast!
  let bs ← if k == "null" then do
      let (h, fs) ← unctor x
      let h := (h.splitOn "Wasm.Heaptype.").getLast!
      match h, fs with
      | "idx", [x] => (unU32 x).map fun x => 8 :: 6 :: bytesLE 4 x
      | _, _ => (heaps.findIdx? (· == h)).map fun i => [8, i.toUInt8]
    else do
      let i ← kinds.findIdx? (·.1 == k)
      let (_, n) ← kinds[i]?
      let v ← match unU32 x with
        | some v => some v
        | none => unbits (8 * n) x
      pure (i.toUInt8 :: bytesLE n v)
  pure (bs ++ List.replicate (17 - bs.length) 0)

-- the values whose bytes are bs
partial def valsOf (bs : List UInt8) : Option (List Val) :=
  match bs with
  | [] => some []
  | 8 :: 6 :: bs => if bs.length < 4 then none else (valsOf (bs.drop 4)).map (.null :: ·)
  | 8 :: _ :: bs => (valsOf bs).map (.null :: ·)
  | k :: bs => do
    let (t, n) ← kinds[k.toNat]?
    if bs.length < n then none else
    let v := unbytesLE (bs.take n)
    let v := match t with
      | "func" => .func
      | "exn" => .exn
      | "extern" => .extern v
      | _ => .num t v
    (valsOf (bs.drop n)).map (v :: ·)

-- how an instantiation ends (Wasm.Made)
inductive Made where
  | inst : Handle → Made
  | unsupported | refused | out_of_memory | trap | exception | out_of_stack | not_done | stuck

def instantiateTerm (c : Cfg) (w : List UInt8) : Made :=
  match c.eval (App Q1 (App Q1 (App Q1 (Ref (c.name "Wasm.instantiate")) (Var 0)) (bytes w)) c.engine) with
  | some ("Wasm.Made.instance", [i, _]) => .inst (.term i)
  | some ("Wasm.Made.unsupported", []) => .unsupported
  | some ("Wasm.Made.refused", []) => .refused
  | some ("Wasm.Made.out__of__memory", []) => .out_of_memory
  | some ("Wasm.Made.trap", []) => .trap
  | some ("Wasm.Made.exception", []) => .exception
  | some ("Wasm.Made.out__of__stack", []) => .out_of_stack
  | some ("Wasm.Made.not__done", []) => .not_done
  | _ => .stuck

-- an instance of the module of the bytes w; the compiled model gives its number with it
def instantiate (c : Cfg) (w : List UInt8) : IO Made := do
  let some r := c.runner | return instantiateTerm c w
  return match ← r.ask ("I".toUTF8.toList ++ (if c.choices then 1 else 0) :: w) with
    | 0 :: n => .inst (.num (unbytesLE n))
    | [1] => .unsupported
    | [2] => .refused
    | [3] => .out_of_memory
    | [4] => .trap
    | [5] => .exception
    | [6] => .out_of_stack
    | [7] => .not_done
    | _ => .stuck

-- how an invocation ends (Wasm.Invoked)
inductive Invoked where
  | values : List Val → Handle → Invoked
  | trap : Handle → Invoked
  | exception : Handle → Invoked
  | out_of_stack : Handle → Invoked
  | not_done | unsupported | stuck

-- the depth past which the engine of assert_exhaustion refuses a call
def exhaustDepth : Nat := 64

def invokeTerm (c : Cfg) (i : Term) (name : List UInt8) (args : List Term) : Invoked :=
  let t := App Q1 (App Q1 (App Q1 (App Q1 (Ref (c.name "Wasm.invoke")) (Var 0)) i) (bytes name)) (list args)
  match c.eval t with
  | some ("Wasm.Invoked.values", [vs, i', _]) =>
    match (unlist vs).bind (·.mapM unval) with
    | some vs => .values vs (.term i')
    | none => .stuck
  | some ("Wasm.Invoked.trap", [i']) => .trap (.term i')
  | some ("Wasm.Invoked.exception", [i']) => .exception (.term i')
  | some ("Wasm.Invoked.out__of__stack", [i']) => .out_of_stack (.term i')
  | some ("Wasm.Invoked.not__done", []) => .not_done
  | some ("Wasm.Invoked.unsupported", []) => .unsupported
  | _ => .stuck

-- an invocation of the export name of the instance i on the arguments args
-- (Wasm.Value), with exhaust on the engine that action says
def invoke (c : Cfg) (i : Handle) (exhaust : Bool) (name : List UInt8) (args : List Term) : IO Invoked := do
  match i, c.runner with
  | .term i, none => return invokeTerm c i name args
  | .num n, some r =>
    let some args := args.mapM argBytes | return .stuck
    return match ← r.ask ("V".toUTF8.toList ++ bytesLE 4 n ++ (if exhaust then 1 else 0) ::
        bytesLE 4 name.length ++ name ++ args.flatten) with
      | 0 :: vs => match valsOf vs with
        | some vs => .values vs i
        | none => .stuck
      | [1] => .trap i
      | [2] => .exception i
      | [3] => .out_of_stack i
      | [4] => .not_done
      | [5] => .unsupported
      | _ => .stuck
  | _, _ => return .stuck

def getGlobalTerm (c : Cfg) (i : Term) (name : List UInt8) : Option (Option Val) :=
  match c.eval (App Q1 (App Q1 (Ref (c.name "Wasm.get")) i) (bytes name)) with
  | some ("Some", [v]) => (unval v).map some
  | some ("None", []) => some none
  | _ => none

-- the value of the global that the instance i exports as name (Wasm.get):
-- none when the model gives none, and nothing when it gets stuck
def getGlobal (c : Cfg) (i : Handle) (name : List UInt8) : IO (Option (Option Val)) := do
  match i, c.runner with
  | .term i, none => return getGlobalTerm c i name
  | .num n, some r =>
    return match ← r.ask ("G".toUTF8.toList ++ bytesLE 4 n ++ name) with
      | 0 :: v => match valsOf v with
        | some [v] => some (some v)
        | _ => none
      | [1] => some none
      | _ => none
  | _, _ => return none

-- Forms
-- -----
--
-- The forms of a module's instructions, of its parts and of their encodings
-- (README 3.1), read from its bytes as the binary format lays them
-- out (spec 5): each instruction (instrForms), each part of a section, and
-- each LEB128 number in it, whose form is its field and its width (the
-- compiler writes a number in its fewest bytes, or in the room that the
-- linker has for it, the spec's reference encoder each size in 5). They cover
-- the subset's sections and instructions; for any other byte, a module has
-- none.

-- a form of a module's part or encoding: a part, by name, or an LEB128 number
-- of a field, with its value and its width
inductive Form where
  | part (name : String)
  | leb (field : String) (value width : Nat)

def Form.show : Form → String
  | .part p => p
  | .leb f _ w => s!"{f}: {w}-byte LEB128"

-- what a module's bytes say: its forms, in order, but those of each
-- function's code (by the function's index), and the index of the function
-- that each export names
structure Coded where
  module : List Form := []
  funcs : List (List Form) := []
  exports : List (List UInt8 × Nat) := []

-- the forms that a passing assertion on the export name runs: the module's,
-- and its function's
def Coded.run (k : Coded) (name : List UInt8) : List String :=
  ((k.module ++ (((List.lookup name k.exports).bind (k.funcs[·]?)).getD [])).map Form.show).eraseDups

-- an LEB128 number of the field at the start of bs (spec 5.2.2), of 7 bits a
-- byte, the lowest first, and at most 10 bytes; and the bytes after it
def leb (field : String) (bs : List UInt8) : Option (Form × List UInt8) :=
  (go bs 10).map fun (v, w, rest) => (.leb field v w, rest)
where
  go : List UInt8 → Nat → Option (Nat × Nat × List UInt8)
  | b :: rest, k + 1 =>
    if b < 128 then some (b.toNat, 1, rest)
    else (go rest k).map fun (v, w, r) => (b.toNat - 128 + 128 * v, w + 1, r)
  | _, _ => none

-- the value of an LEB128 number's form
def Form.value : Form → Nat
  | .leb _ v _ => v
  | .part _ => 0

-- n items at the start of bs, each read by item, and the bytes after them
def items (n : Nat) (bs : List UInt8) (item : List UInt8 → Option (α × List UInt8)) :
    Option (List α × List UInt8) :=
  match n with
  | 0 => some ([], bs)
  | m + 1 => do
    let (x, bs) ← item bs
    let (xs, bs) ← items m bs item
    pure (x :: xs, bs)

-- a vector (spec 5.1.3) of the section what: its length's form, and its items
def vec (what : String) (bs : List UInt8) (item : List UInt8 → Option (α × List UInt8)) :
    Option (Form × List α) := do
  let (n, bs) ← leb s!"{what} section count" bs
  let (xs, []) ← items n.value bs item | none
  pure (n, xs)

-- the immediates of an instruction of the subset (spec 5.4)
inductive Imm where
  | none | label | br_table | func | local | global | value | memarg | memory | blocktype | indirect | exit

-- the instructions of the subset that the compiler emits or once did, by opcode
def opcodes : List (UInt8 × String × Imm) := [
  (0x00, "unreachable", .none),
  (0x02, "block", .blocktype), (0x03, "loop", .blocktype), (0x04, "if", .blocktype), (0x05, "else", .none),
  (0x0C, "br", .label), (0x0D, "br_if", .label), (0x0E, "br_table", .br_table), (0x0F, "return", .none),
  (0x10, "call", .func), (0x12, "return_call", .func), (0x13, "return_call_indirect", .indirect),
  (0x1B, "select", .none),
  (0x20, "local.get", .local), (0x21, "local.set", .local), (0x22, "local.tee", .local),
  (0x23, "global.get", .global), (0x24, "global.set", .global),
  (0x28, "i32.load", .memarg), (0x29, "i64.load", .memarg), (0x2D, "i32.load8_u", .memarg), (0x31, "i64.load8_u", .memarg),
  (0x36, "i32.store", .memarg), (0x37, "i64.store", .memarg), (0x3A, "i32.store8", .memarg), (0x3C, "i64.store8", .memarg),
  (0x3F, "memory.size", .memory), (0x40, "memory.grow", .memory),
  (0x41, "i32.const", .value), (0x42, "i64.const", .value), (0x45, "i32.eqz", .none),
  (0x46, "i32.eq", .none), (0x47, "i32.ne", .none), (0x49, "i32.lt_u", .none),
  (0x4B, "i32.gt_u", .none), (0x4D, "i32.le_u", .none), (0x4F, "i32.ge_u", .none),
  (0x50, "i64.eqz", .none), (0x51, "i64.eq", .none), (0x54, "i64.lt_u", .none), (0x59, "i64.ge_s", .none), (0x5A, "i64.ge_u", .none),
  (0x6A, "i32.add", .none), (0x6B, "i32.sub", .none), (0x6C, "i32.mul", .none), (0x71, "i32.and", .none),
  (0x72, "i32.or", .none), (0x74, "i32.shl", .none), (0x76, "i32.shr_u", .none),
  (0x79, "i64.clz", .none), (0x7A, "i64.ctz", .none), (0x7B, "i64.popcnt", .none),
  (0x7C, "i64.add", .none), (0x7D, "i64.sub", .none), (0x7E, "i64.mul", .none),
  (0x80, "i64.div_u", .none), (0x82, "i64.rem_u", .none), (0x83, "i64.and", .none),
  (0x84, "i64.or", .none), (0x85, "i64.xor", .none), (0x86, "i64.shl", .none), (0x88, "i64.shr_u", .none),
  (0xA7, "i32.wrap_i64", .none), (0xAC, "i64.extend_i32_s", .none), (0xAD, "i64.extend_i32_u", .none)]

-- the forms of the instruction x inside the labels ls (innermost first, each
-- by its kind): its own form first, then those of its immediates; and the
-- bytes after them. Its own form is its name, but a load's or store's holds
-- its offset; a branch's, whether it leaves its innermost label (depth 0) or
-- more, and the kind of the label that it goes to; and a block's or loop's,
-- its block type, which is also the kind of its label. A memarg's alignment
-- of 2^6 or more has the number of a memory after it
def instrForms (x : String) (ls : List String) (bs : List UInt8) : Imm → Option (List Form × List UInt8)
  | .none => some ([.part x], bs)
  | .label => (leb s!"{x} label" bs).map fun (l, bs) =>
    ([.part s!"{x} depth {if l.value == 0 then "0" else ">0"} to {ls.getD l.value "?"}", l], bs)
  | .br_table => do
    let (n, bs) ← leb s!"{x} count" bs
    let (ts, bs) ← items n.value bs (leb s!"{x} label")
    let (d, bs) ← leb s!"{x} default" bs
    let target (l : Form) := Form.part s!"{x} depth {if l.value == 0 then "0" else ">0"} to {ls.getD l.value "?"}"
    pure ([.part x, n] ++ ts.flatMap (fun l => [target l, l]) ++ [target d, d], bs)
  | .func | .local | .global => (leb s!"{x} index" bs).map fun (f, bs) => ([.part x, f], bs)
  | .indirect => do
    let (y, bs) ← leb s!"{x} type index" bs
    let (z, bs) ← leb s!"{x} table index" bs
    pure ([.part x, y, z], bs)
  | .exit => some ([.part x], bs)
  | .value => (leb s!"{x} immediate" bs).map fun (f, bs) => ([.part x, f], bs)
  | .memory => (leb s!"{x} memory index" bs).map fun (f, bs) => ([.part x, f], bs)
  | .memarg => do
    let (a, bs) ← leb s!"{x} alignment" bs
    guard (a.value < 128)
    -- from 64 on, the number of the memory comes next (spec 5.4.6)
    let (m, bs) ← if a.value < 64 then pure ([], bs) else
      (leb s!"{x} memory index" bs).map fun (m, bs) => ([.part s!"{x} with a memory index", m], bs)
    let (o, bs) ← leb s!"{x} offset" bs
    pure ([.part s!"{x} offset {o.value}", .part s!"{x} alignment: {a.value % 64}"] ++ m ++ [o], bs)
  | .blocktype =>
    match bs with
    | 0x40 :: bs => some ([.part s!"{x} empty"], bs)
    | 0x7F :: bs => some ([.part s!"{x} i32"], bs)
    | 0x7E :: bs => some ([.part s!"{x} i64"], bs)
    | b :: _ =>
      if 0x40 ≤ b ∧ b < 0x80 then none
      else (leb s!"{x} type index" bs).map fun (f, bs) => ([.part s!"{x} index", f], bs)
    | [] => none

-- the forms of the instructions at the start of bs, up to the end of the
-- block that holds them, inside the labels ls (innermost first, the
-- function's last), after the forms fs; and the bytes after it
partial def instrsForms (bs : List UInt8) (ls : List String) (fs : Array Form) :
    Option (Array Form × List UInt8) :=
  match bs, ls with
  | 0x0B :: bs, [_] => some (fs, bs)
  | 0x0B :: bs, _ :: ls => instrsForms bs ls fs
  | op :: bs, _ => do
    let (_, x, imm) ← opcodes.find? (·.1 == op)
    let (f, bs) ← instrForms x ls bs imm
    let ls := if op == 0x02 || op == 0x03 || op == 0x04 then (f.head?.map Form.show).getD "?" :: ls else ls
    instrsForms bs ls (fs ++ f.toArray)
  | _, _ => none

-- the number types that the compiler uses
def numType : UInt8 → Option String
  | 0x7F => some "i32"
  | 0x7E => some "i64"
  | _ => none

-- a group of locals (spec 5.5.13)
def localsForm (bs : List UInt8) : Option (List Form × List UInt8) := do
  let (n, b :: bs) ← leb "local group size" bs | none
  pure ([n, .part s!"locals of {← numType b}"], bs)

-- a function's code (spec 5.5.13): the forms of its size, locals and body
def codeForms (bs : List UInt8) : Option (List Form × List UInt8) := do
  let (n, bs) ← leb "code size" bs
  guard (n.value ≤ bs.length)
  let (g, c) ← leb "local groups count" (bs.take n.value)
  let (ls, c) ← items g.value c localsForm
  let (fs, []) ← instrsForms c ["function"] #[] | none
  let groups := match g.value with
    | 0 => "no locals" | 1 => "one group of locals" | _ => "groups of locals"
  pure (n :: g :: .part groups :: ls.flatten ++ fs.toList, bs.drop n.value)

-- n bytes at the start of bs, and the bytes after them
def bytesOf (n : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

-- a function type (spec 5.3.7), of number parameters and results. The compiler has one type
-- for each number of words, up to a number that the program decides: so its form has none
def typeForms (bs : List UInt8) : Option (List Form × List UInt8) := do
  let 0x60 :: bs := bs | none
  let (p, bs) ← leb "type parameters count" bs
  let (ps, bs) ← bytesOf p.value bs
  let (q, bs) ← leb "type results count" bs
  let (qs, bs) ← bytesOf q.value bs
  let ts ← (ps ++ qs).mapM numType
  let kinds := ts.eraseDups
  pure ([.part s!"type of {if kinds.isEmpty then "nothing" else ", ".intercalate kinds} with {if q.value ≤ 1 then "at most one result" else "results"}", p, q], bs)

-- an export (spec 5.5.10): its forms, and a function's name and index
def exportPartForms (bs : List UInt8) : Option ((List Form × Option (List UInt8 × Nat)) × List UInt8) := do
  let (n, bs) ← leb "export name length" bs
  let (name, bs) ← bytesOf n.value bs
  let (kind, func, bs) ← match bs with
    | 0x00 :: bs => some ("export of a function", true, bs)
    | 0x02 :: bs => some ("export of the memory", false, bs)
    | k :: bs => some (s!"export of kind {k}", false, bs)
    | [] => none
  let (i, bs) ← leb "export index" bs
  pure (([n, .part kind, i], if func then some (name, i.value) else none), bs)

-- a memory (spec 5.3.12) of a minimum only
def memoryForms : List UInt8 → Option (List Form × List UInt8)
  | 0x00 :: bs => (leb "memory minimum" bs).map fun (m, bs) => ([.part "memory limits: a minimum only", m], bs)
  | _ => none

-- a table (spec 5.3.13) of functions, of a minimum only
def tableForms : List UInt8 → Option (List Form × List UInt8)
  | 0x70 :: 0x00 :: bs => (leb "table minimum" bs).map fun (m, bs) => ([.part "table of functions: a minimum only", m], bs)
  | _ => none

-- a global (spec 5.5.7) of 64 bits that can change, which starts as a constant
def globalForms : List UInt8 → Option (List Form × List UInt8)
  | 0x7E :: 0x01 :: 0x42 :: bs => do
    let (v, 0x0B :: bs) ← leb "global i64.const immediate" bs | none
    pure ([.part "global of i64 that changes", v], bs)
  | _ => none

-- an active element segment of table 0 (spec 5.5.12) with the numbers of functions, whose
-- offset is i32.const 0
def elemForms (bs : List UInt8) : Option (List Form × List UInt8) := do
  let (f, 0x41 :: 0x00 :: 0x0B :: bs) ← leb "element segment flag" bs | none
  guard (f.value == 0)
  let (n, bs) ← leb "element segment count" bs
  let (is, bs) ← items n.value bs (leb "element function index")
  pure (f :: .part "active element segment of table 0" :: n :: is, bs)

-- an active data segment of memory 0 (spec 5.5.14), whose offset is
-- i32.const n end
def dataForms (bs : List UInt8) : Option (List Form × List UInt8) := do
  let (f, 0x41 :: bs) ← leb "data segment flag" bs | none
  guard (f.value == 0)
  let (o, 0x0B :: bs) ← leb "data offset i32.const immediate" bs | none
  let (n, bs) ← leb "data length" bs
  let (_, bs) ← bytesOf n.value bs
  pure ([f, .part "active data segment of memory 0", o, n], bs)

-- a function's code, or none of its forms when it leaves the subset: its size
-- says where the next one starts
def looseCodeForms (bs : List UInt8) : Option (List Form × List UInt8) :=
  (codeForms bs).orElse fun _ => do
    let (n, bs) ← leb "code size" bs
    guard (n.value ≤ bs.length)
    pure ([], bs.drop n.value)

-- the section of the id (spec 5.5.2), whose content is c, in k; loose, it
-- takes each function's code that leaves the subset as one of no forms
def sectionForms (loose : Bool) (k : Coded) (id : UInt8) (c : List UInt8) : Option Coded :=
  let forms (fs : List Form) := { k with module := k.module ++ fs }
  match id with
  | 1 => (vec "type" c typeForms).map fun (f, fs) => forms (f :: fs.flatten)
  | 3 => (vec "function" c fun bs => (leb "function type index" bs)).map fun (f, fs) => forms (f :: fs)
  | 4 => (vec "table" c tableForms).map fun (f, fs) => forms (f :: fs.flatten)
  | 5 => (vec "memory" c memoryForms).map fun (f, fs) => forms (f :: fs.flatten)
  | 6 => (vec "global" c globalForms).map fun (f, fs) => forms (f :: fs.flatten)
  | 9 => (vec "element" c elemForms).map fun (f, fs) => forms (f :: fs.flatten)
  | 7 => (vec "export" c exportPartForms).map fun (f, es) =>
    { forms (f :: (es.map (·.1)).flatten) with exports := es.filterMap (·.2) }
  | 10 => (vec "code" c (if loose then looseCodeForms else codeForms)).map fun (f, cs) =>
    { forms [f] with funcs := cs }
  | 11 => (vec "data" c dataForms).map fun (f, fs) => forms (f :: fs.flatten)
  | 0 => (leb "custom section name length" c).map fun (n, _) => forms [.part "custom section", n]
  | _ => none

def sectionName : UInt8 → String
  | 0 => "custom" | 1 => "type" | 3 => "function" | 4 => "table" | 5 => "memory" | 6 => "global" | 7 => "export"
  | 9 => "element" | 10 => "code" | 11 => "data"
  | _ => "?"

-- the forms of the sections at the start of bs, in k; loose, a section that
-- leaves the subset gives none of its forms, and the others still count
partial def sectionsForms (loose : Bool) (k : Coded) : List UInt8 → Option Coded
  | [] => some k
  | id :: bs => do
    let (n, bs) ← leb s!"{sectionName id} section size" bs
    let (c, bs) ← bytesOf n.value bs
    let k := { k with module := k.module ++ [n] }
    let k ← if loose then pure ((sectionForms loose k id c).getD k) else sectionForms loose k id c
    sectionsForms loose k bs

-- what the bytes of a module say (spec 5.5.17): its header, then its
-- sections; nothing for bytes that are not one. The compiler's modules are
-- read strictly, so that each of their forms counts; a test's module loosely
-- (sectionsForms), since a form that it runs counts wherever it is
def coded (w : List UInt8) (loose := false) : Coded :=
  match w with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: bs => (sectionsForms loose {} bs).getD {}
  | _ => {}

-- the widths of an LEB128 number of 32 bits: 1 to ⌈32/7⌉ bytes
def u32Widths : List Nat := List.range' 1 ((32 + 6) / 7)

-- Scripts
-- -------

-- what cut.ml says of the module that a command of the script defines
-- (x.facts): why it is outside the subset (none: it is inside), and its
-- exports that change nothing in an instance
structure Facts where
  outside : List String := []
  pure : List (List UInt8) := []

-- why the model refuses a module of these facts: the first reason of cut.ml's,
-- when cut.ml finds it outside the subset
def Facts.why (f : Facts) : Option String := f.outside.head?

-- an instance, with the facts and what the bytes of its module say, or why
-- there is none
inductive Inst where
  | ok : Handle → Facts → Coded → Inst
  | none : String → Inst

structure St where
  -- the modules that the script defines: each with its name if it has one,
  -- its bytes, and its facts
  defs : List (Option String × List UInt8 × Facts) := []
  -- the instances, the newest first, each with its name if it has one
  insts : List (Option String × Inst) := []
  pass : Nat := 0
  fail : Nat := 0
  unsupported : Nat := 0
  notDone : Nat := 0
  failures : Array String := #[]
  -- the causes of the unsupported assertions, each with how many it has
  causes : List (String × Nat) := []
  -- the forms that passing assertions ran
  forms : List String := []
  -- the names that register gives instances, each with its instance's
  -- position from the oldest
  regs : List (List UInt8 × Nat) := []

-- the counts cs, with one more for k
def bump (cs : List (String × Nat)) (k : String) (n : Nat := 1) : List (String × Nat) :=
  if cs.any (·.1 == k) then cs.map fun (j, m) => (j, if j == k then m + n else m) else cs ++ [(k, n)]

def St.add (s : St) (n : Option String) (i : Inst) : St := { s with insts := (n, i) :: s.insts }

-- the position of the instance of the name, or of the newest
def St.find (s : St) : Option String → Option Nat
  | none => if s.insts.isEmpty then none else some 0
  | some k => s.insts.findIdx? (·.1 == some k)

def St.get (s : St) (n : Option String) : Option Inst :=
  (s.find n).bind fun j => s.insts[j]?.map (·.2)

def St.defn (s : St) (n : Option String) : Option (List UInt8 × Facts) :=
  match n with
  | none => s.defs.head?.map (·.2)
  | some k => (s.defs.find? (·.1 == some k)).map (·.2)

def St.passed (s : St) : St := { s with pass := s.pass + 1 }
def St.unsup (s : St) (why : String) : St :=
  { s with unsupported := s.unsupported + 1, causes := bump s.causes why }

-- s after a passing assertion on the export name of the instance n
def St.ran (s : St) (n : Option String) (name : List UInt8) : St :=
  match s.get n with
  | some (.ok _ _ k) => { s.passed with forms := (s.forms ++ k.run name).eraseDups }
  | _ => s.passed
def St.notdone (s : St) : St := { s with notDone := s.notDone + 1 }
def St.failed (s : St) (why : String) (e : Sexp) : St :=
  { s with fail := s.fail + 1, failures := s.failures.push s!"{why}: {(e.show).take 300}" }

def strOf : Sexp → Option (List UInt8)
  | .str b => some b
  | _ => none

-- a module of the script: its name and bytes
def moduleOf : List Sexp → Option (Option String × List UInt8)
  | .atom "binary" :: ss => (ss.mapM strOf).map fun bs => (none, bs.flatten)
  | .atom n :: .atom "binary" :: ss =>
    if n.startsWith "$" then (ss.mapM strOf).map fun bs => (some n, bs.flatten) else none
  | _ => none

-- the names in (module instance $i? $d?): the instance's, and the definition's
def instanceNames : List Sexp → Option String × Option String
  | [.atom i, .atom d] => (some i, some d)
  | [.atom i] => (some i, none)
  | _ => (none, none)

-- Imports
-- -------
--
-- A module outside the subset for its imports may change an instance that it
-- imports from (its start function, or its active segments, writing to an
-- imported table or memory). The model does not run it, so each instance that
-- the script registers under one of the module names that it imports from is
-- then in a state that the script does not expect, as St.after says.

-- the bytes after an LEB128 number at the start of bs
def skipLeb (bs : List UInt8) : Option (List UInt8) := (leb "" bs).map (·.2)

-- the bytes after a value type or a reference type (spec 5.3): 0x63 and 0x64
-- take a heap type after them
def skipType : List UInt8 → Option (List UInt8)
  | 0x63 :: bs | 0x64 :: bs => skipLeb bs
  | _ :: bs => some bs
  | [] => none

-- the bytes after limits (spec 5.3.10): their flags, a minimum, and a
-- maximum when the flags' bit 0 is set
def skipLimits : List UInt8 → Option (List UInt8)
  | f :: bs => do
    let bs ← skipLeb bs
    if f &&& 1 == 1 then skipLeb bs else some bs
  | [] => none

-- the module name of the import at the start of bs (spec 5.5.5), and the
-- bytes after the import
def importOf (bs : List UInt8) : Option (List UInt8 × List UInt8) := do
  let (n, bs) ← leb "" bs
  let m := bs.take n.value
  let (k, bs) ← leb "" (bs.drop n.value)
  let rest ← match bs.drop k.value with
    | 0x00 :: bs => skipLeb bs
    | 0x01 :: bs => skipType bs >>= skipLimits
    | 0x02 :: bs => skipLimits bs
    | 0x03 :: bs => (skipType bs).map (·.drop 1)
    | 0x04 :: _ :: bs => skipLeb bs
    | _ => none
  pure (m, rest)

-- the module names that the sections bs import from
partial def importSections : List UInt8 → List (List UInt8)
  | id :: bs =>
    match leb "" bs with
    | some (n, bs) =>
      let c := bs.take n.value
      let here := if id == 2 then
        ((leb "" c).bind fun (k, c) => items k.value c importOf).map (·.1) |>.getD []
      else []
      here ++ importSections (bs.drop n.value)
    | none => []
  | [] => []

-- the module names that the module of the bytes w imports from
def importNames (w : List UInt8) : List (List UInt8) := importSections (w.drop 8)

-- s after register name, of the instance n
def St.register (s : St) (name : List UInt8) (n : Option String) : St :=
  match s.find n with
  | some j => { s with regs := (name, s.insts.length - 1 - j) :: s.regs }
  | none => s

-- s after the model did not run the module of the bytes w, outside the subset
-- for the reason why: each instance registered under a name that it imports
-- from has no state that the script expects
def St.touch (s : St) (w : List UInt8) (why : String) : St :=
  let names := importNames w
  let ids := s.regs.filterMap fun (r, id) => if names.contains r then some id else none
  let len := s.insts.length
  { s with insts := s.insts.mapIdx fun j (k, i) =>
      if ids.contains (len - 1 - j) then
        (k, match i with
          | .ok .. => .none why
          | i => i)
      else (k, i) }

-- s with the instance n of the module of the bytes w and the facts f. The
-- model must instantiate it, unless it is outside the subset: then there is
-- no instance, and the reason is why
def St.instance (s : St) (c : Cfg) (n : Option String) (w : List UInt8) (f : Facts) : IO St := do
  let failed (why : String) :=
    (s.failed why (.list [.atom "module", .atom "binary", .str w])).add n (.none why)
  return match ← instantiate c w, f.why with
  | .inst i, _ => s.add n (.ok i f (coded w (loose := true)))
  | .unsupported, some why => (s.touch w why).add n (.none why)
  | .unsupported, none => failed "a module of the subset that the model refuses"
  | .refused, _ => failed "a module that the engine refuses"
  | .out_of_memory, _ => failed "a module that runs out of memory at instantiation"
  | .trap, _ => failed "a module that traps at instantiation"
  | .exception, _ => failed "a module that throws an exception at instantiation"
  | .out_of_stack, _ => failed "a module that exhausts the call stack at instantiation"
  | .not_done, _ => s.notdone.add n (.none "a module whose instantiation ran out of fuel")
  | .stuck, _ => failed "a module that gets stuck at instantiation"

-- (assert_trap (module ...) _): the module of the bytes w, of the facts f,
-- traps when it is instantiated
def St.assertTrap (s : St) (c : Cfg) (e : Sexp) : Option (List UInt8 × Facts) → IO St
  | none => return s.unsup "no module"
  | some (w, f) => return match ← instantiate c w, f.why with
    | .trap, _ => s.passed
    | .unsupported, some why => (s.touch w why).unsup why
    | .unsupported, none => s.failed "refused a module of the subset" e
    | .not_done, _ => s.notdone
    | _, _ => s.failed "did not trap at instantiation" e

-- the instance and the export that an action, (invoke $i? "name" consts*),
-- names
def target : Sexp → Option (Option String × List UInt8)
  | .list (.atom "invoke" :: .atom n :: .str name :: _) => some (some n, name)
  | .list (.atom "invoke" :: .str name :: _) => some (none, name)
  | _ => none

-- why an action on the instance n is outside the subset, when the instance
-- says it is
def St.why (s : St) (n : Option String) : Option String :=
  match s.get n with
  | some (.ok _ _ _) => none
  | some (.none why) => some why
  | none => some "no module"

-- an action: the instance and the export it names, what the model gives,
-- which is unsupported when the instance or the values are outside the
-- subset, and then why. With exhaust, the model runs it on an engine that
-- holds exhaustDepth frames at each of its next exhaustDepth + 1 calls: a
-- runaway recursion makes no call that returns, so the last of them is past
-- that depth, and the engine refuses it
def action (c : Cfg) (s : St) (e : Sexp) (exhaust := false) :
    IO (Option (Option String × List UInt8 × Invoked × String)) :=
  let calls := list (List.replicate (exhaustDepth + 1) (Form.nat exhaustDepth))
  let run (n : Option String) (name : List UInt8) (args : List Sexp) := do
    let why := (s.why n).getD "an export that the model does not run"
    let (r, why) ← match s.get n, args.mapM c.literal with
      | some (.ok i _ _), .ok vs =>
        match if exhaust then c.withCalls i calls else some i with
        | some i => pure (← invoke c i exhaust name vs, why)
        | none => pure (.unsupported, "an instance whose answers to calls the harness does not find")
      | some (.ok _ _ _), .error why => pure (.unsupported, why)
      | _, _ => pure (.unsupported, why)
    return some (n, name, r, why)
  match e with
  | .list (.atom "invoke" :: .atom n :: .str name :: args) => run (some n) name args
  | .list (.atom "invoke" :: .str name :: args) => run none name args
  | _ => return none

-- the instance after an action on its export. When the model does not run the
-- action to its end, and the export may change the instance, the instance is
-- not in the state that the script expects after it, so the commands on it
-- after that are unsupported, for the reason why. An action that exhausted the
-- call stack leaves the instance as it was at the refused call: the spec's
-- tests hold on every engine, whatever the depth at which it refuses, so the
-- commands after it hold from there, with the harness's answers to calls again
-- (none: it grants each).
def St.after (s : St) (c : Cfg) (n : Option String) (name : List UInt8) (r : Invoked) (why : String) : St :=
  match (s.find n).bind fun j => s.insts[j]?.map (j, ·) with
  | some (j, k, .ok i f m) =>
    let lost (why : String) : Inst := if f.pure.contains name then .ok i f m else .none why
    let i' : Inst := match r with
      | .values _ i' | .trap i' | .exception i' => .ok i' f m
      | .unsupported => lost why
      | .out_of_stack i' => match c.withCalls i' (list []) with
        | some i'' => .ok i'' f m
        | none => lost "an action that exhausted the call stack"
      | .not_done => lost "an action that ran out of fuel"
      | .stuck => lost "an action that got stuck"
    { s with insts := s.insts.set j (k, i') }
  | _ => s

-- the values vs hold for the result patterns ps
def holds (ps : List (Val → Bool)) (vs : List Val) : Bool :=
  ps.length == vs.length && (ps.zip vs).all fun (p, v) => p v

def showVals (vs : List Val) : String := " ".intercalate (vs.map Val.show)

-- the assertion e on the action a: the model runs it, with exhaust as action
-- takes it; values (of the values that it gives), trap, exception and
-- exhausted (the engine refused a call) say what the assertion then gives,
-- each from the state after the action, the instance and the export; any
-- other end is the same for each assertion
def St.assertOn (s : St) (c : Cfg) (e a : Sexp)
    (values : St → Option String → List UInt8 → List Val → St)
    (trap : St → Option String → List UInt8 → St := fun s _ _ => s.failed "trapped" e)
    (exception : St → Option String → List UInt8 → St := fun s _ _ => s.failed "threw an exception" e)
    (exhaust := false)
    (exhausted : St → Option String → List UInt8 → St := fun s _ _ => s.failed "exhausted the call stack" e) :
    IO St := do
  return match ← action c s a exhaust with
  | none => s.unsup "actions of another kind"
  | some (n, name, r, why) =>
    let s := s.after c n name r why
    match r with
    | .values vs _ => values s n name vs
    | .trap _ => trap s n name
    | .exception _ => exception s n name
    | .out_of_stack _ => exhausted s n name
    | .not_done => s.notdone
    | .unsupported => s.unsup why
    | .stuck => s.failed "stuck" e

-- (assert_return (get $i? "name") pattern): the global that the instance
-- exports as name holds a value that the pattern holds for
def St.assertGet (s : St) (c : Cfg) (e : Sexp) (g : List Sexp) (ps : List Sexp) : IO St := do
  let (n, name) := match g with
    | [.atom n, .str name] => (some n, name)
    | [.str name] => (none, name)
    | _ => (none, [])
  match s.get n, ps.mapM resultPat with
  | some (.ok i _ _), .ok ps => return match ← getGlobal c i name with
    | some (some v) => if holds ps [v] then s.passed else s.failed s!"gave {v.show}" e
    | some none => s.failed "no such global" e
    | none => s.failed "stuck" e
  | some (.ok _ _ _), .error why => return s.unsup why
  | _, _ => return s.unsup ((s.why n).getD "no module")

-- the command e of the script, its k-th; facts gives cut.ml's facts of the
-- module that a command defines
def command (c : Cfg) (facts : Nat → Facts) (k : Nat) (s : St) (e : Sexp) : IO St := do
  match e with
  | .list (.atom "module" :: .atom "definition" :: rest) =>
    match moduleOf rest with
    | some (n, w) => return { s with defs := (n, w, facts k) :: s.defs }
    | none => return s
  | .list (.atom "module" :: .atom "instance" :: rest) =>
    let (n, d) := instanceNames rest
    match s.defn d with
    | some (w, f) => s.instance c n w f
    | none => return s.add n (.none "no module")
  | .list (.atom "module" :: rest) =>
    match moduleOf rest with
    | some (n, w) => s.instance c n w (facts k)
    | none =>
      let n := match rest with | .atom n :: _ => if n.startsWith "$" then some n else none | _ => none
      return s.add n (.none "a module of the text format")
  -- the modules that import what register names are outside the subset
  | .list [.atom "register", .str name] => return s.register name none
  | .list [.atom "register", .str name, .atom n] => return s.register name (some n)
  | .list [.atom "register", _] | .list [.atom "register", _, _] => return s
  | .list (.atom "invoke" :: _) =>
    match ← action c s e with
    | some (n, name, r, why) => return s.after c n name r why
    | none => return s
  | .list (.atom "get" :: _) => return s
  | .list (.atom "assert_return" :: .list (.atom "get" :: g) :: pats) => s.assertGet c e g pats
  | .list (.atom "assert_return" :: a :: pats) =>
    s.assertOn c e a fun s n name vs =>
      match pats.mapM resultPat with
      | .error why => s.unsup why
      | .ok ps => if holds ps vs then s.ran n name else s.failed s!"gave {showVals vs}" e
  | .list [.atom "assert_trap", .list (.atom "module" :: .atom "instance" :: rest), _] =>
    s.assertTrap c e (s.defn (instanceNames rest).2)
  | .list [.atom "assert_trap", .list (.atom "module" :: rest), _] =>
    s.assertTrap c e ((moduleOf rest).map fun (_, w) => (w, facts k))
  | .list [.atom "assert_trap", a, _] =>
    s.assertOn c e a (fun s _ _ vs => s.failed s!"gave {showVals vs}" e) (fun s n name => s.ran n name)
  | .list [.atom "assert_exception", a] =>
    s.assertOn c e a (fun s _ _ vs => s.failed s!"gave {showVals vs}" e)
      (exception := fun s n name => s.ran n name)
  | .list [.atom "assert_exhaustion", a, _] =>
    s.assertOn c e a (fun s _ _ vs => s.failed s!"gave {showVals vs}" e)
      (exhaust := true) (exhausted := fun s n name => s.ran n name)
  -- a module that the spec does not link has imports: none of the subset has
  | .list [.atom "assert_unlinkable", .list (.atom "module" :: .atom "instance" :: rest), _] =>
    match s.defn (instanceNames rest).2 with
    | some (_, f) =>
      match f.why with
      | some why => return s.unsup why
      | none => return s.failed "a module of the subset that the spec does not link" e
    | none => return s.unsup "no module"
  | .list [.atom kind, .list (.atom "module" :: rest), _] =>
    if kind == "assert_invalid" || kind == "assert_malformed" then
      match moduleOf rest with
      | none => return s.unsup "modules of the text format"
      | some (_, w) =>
        return match ← instantiate c w with
        | .unsupported => s.passed
        | .stuck => s.failed "stuck" e
        | _ => s.failed "accepted" e
    else return s.unsup s!"{kind} assertions"
  -- another assertion on an action: the model does not check it, but the
  -- spec's harness runs the action
  | .list (.atom kind :: a :: _) =>
    match target a with
    | some (n, name) =>
      let why := (s.why n).getD s!"{kind} assertions"
      return (s.after c n name .unsupported why).unsup why
    | none => return s.unsup s!"{kind} assertions"
  | _ => return s.unsup "commands of another kind"

-- cut.ml's facts of the module that each command defines: x.facts, which
-- cut.ml writes next to the binary script x.bin.wast
def factsOf (path : String) : IO (Nat → Facts) := do
  let p := String.ofList (path.toList.take (path.length - ".bin.wast".length)) ++ ".facts"
  match parseSeq (← IO.FS.readFile p).toList false #[] with
  | .error msg => throw (IO.userError s!"{p}: {msg}")
  | .ok (es, _) =>
    let text (bs : List UInt8) : String := String.ofList (bs.map fun b => Char.ofNat b.toNat)
    let lines := es.filterMap fun e => match e with
      | .list (.atom kind :: .atom i :: xs) => i.toNat?.map ((kind, ·, xs.filterMap strOf))
      | _ => none
    return fun k => lines.foldl (init := {}) fun (f : Facts) (kind, i, xs) =>
      if i != k then f else match kind with
        | "outside" => { f with outside := xs.map text }
        | "pure" => { f with pure := xs }
        | _ => f

def runFile (c : Cfg) (h : IO.FS.Handle) (path : String) : IO St := do
  let text ← IO.FS.readFile path
  let facts ← factsOf path
  match parseSeq text.toList false #[] with
  | .error msg => throw (IO.userError s!"{path}: {msg}")
  | .ok (cmds, _) =>
    if let some r := c.runner then discard (r.ask "N".toUTF8.toList)
    let mut s : St := {}
    let mut k := 0
    for e in cmds do
      s ← command c facts k s e
      k := k + 1
      if k % 10 == 0 then
        h.putStrLn s!"  {path}: {k}/{cmds.length} commands, {s.pass} passed, {s.fail} failed"
        h.flush
    pure s

-- what a run that took t seconds, and in which nothing failed or ran out of fuel, adds to the
-- report. The last line says that the record is whole
def St.record (s : St) (t : Nat) : String :=
  "\n".intercalate (s!"{s.pass}\t{s.unsupported}\t{t}" :: s.causes.map (fun (why, n) => s!"cause\t{n}\t{why}") ++
    s.forms.map (s!"form\t{·}") ++ ["end"])

-- the run of a record, and its time; none when the text is not a whole record
def St.ofRecord (text : String) : Option (St × Nat) := do
  let head :: lines := text.splitOn "\n" | none
  let [pass, unsupported, t] := head.splitOn "\t" | none
  guard (lines.getLast? == some "end")
  let s : St := { pass := ← pass.toNat?, unsupported := ← unsupported.toNat? }
  let s ← lines.dropLast.foldlM (init := s) fun s l => match l.splitOn "\t" with
    | ["cause", n, why] => n.toNat?.map fun n => { s with causes := s.causes ++ [(why, n)] }
    | ["form", f] => some { s with forms := s.forms ++ [f] }
    | _ => none
  pure (s, ← t.toNat?)

-- the modules of the bytes that src/Compiler/tests/forms.bend gives, each after its length in
-- 4 bytes, the lowest first: they have each form that the compiler writes
partial def compilerModules : List UInt8 → List (List UInt8)
  | a :: b :: c :: d :: bs =>
    let n := [d, c, b, a].foldl (fun n x => 256 * n + x.toNat) 0
    bs.take n :: compilerModules (bs.drop n)
  | _ => []

-- the numbers in LEB128 that the program decides, which the compiler writes in their fewest
-- bytes: each one takes each width that a number of 32 bits can have
def decided : List String :=
  ["type section size", "type section count", "type parameters count",
   "function section size", "function section count", "function type index",
   "table section size", "table minimum",
   "element section size", "element segment count", "element function index",
   "code section size", "code section count", "code size", "local group size",
   "local.get index", "local.set index", "local.tee index", "i64.load offset", "i64.store offset",
   "return_call_indirect type index", "custom section size"]

-- the name in the book of the model's def k: k when the entry file defines
-- it, else f_3a_k for the one file f that does (bend -o)
def resolve (B : Book) (k : String) : IO String :=
  if (B.get k).isSome then pure k else
  match B.defs.filter (·.k.endsWith s!"_3a_{k}") with
  | [d] => pure d.k
  | ds => throw (IO.userError s!"the book has {ds.length} defs {k}: {ds.map (·.k)}")

-- the time in seconds of each script in an earlier report
def priorTimes (text : String) : List (String × Nat) :=
  text.splitOn "\n" |>.filterMap fun l =>
    match l.splitOn ": ", l.splitOn ", " with
    | p :: _, parts@(_ :: _) =>
      if l.startsWith " " then none else
      (parts.getLast!.dropRight 2).toNat?.map (p, ·)
    | _, _ => none

-- the scripts of the queue q, one at a time, each with its time in seconds and whether its
-- record gave it, into rs; THREADS of these share the queue
partial def worker (c : Cfg) (h : IO.FS.Handle) (records : List (String × String)) (q : IO.Ref (List String))
    (rs : IO.Ref (List (String × St × Bool))) : IO Unit := do
  match ← q.modifyGet fun ps => match ps with | [] => (none, []) | p :: ps => (some p, ps) with
  | none => pure ()
  | some p =>
    let record := (System.FilePath.mk p).fileName.bind (List.lookup · records)
    let old ← match record with
      | some f => if ← System.FilePath.pathExists f then pure (St.ofRecord (← IO.FS.readFile f)) else pure none
      | none => pure none
    let (s, t) ← match old with
      | some r => pure r
      | none => do
        let t0 ← IO.monoMsNow
        let s ← runFile c h p
        let t1 ← IO.monoMsNow
        let t := (t1 - t0) / 1000
        if let some f := record then
          if s.fail == 0 && s.notDone == 0 then
            -- a run that stops here leaves no part of a record at f
            IO.FS.writeFile s!"{f}.new" (s.record t)
            IO.FS.rename s!"{f}.new" f
        pure (s, t)
    -- one write, so that the other threads' lines do not come between
    h.putStr ("\n".intercalate (s!"{p}: {s.pass} passed, {s.fail} failed, {s.unsupported} unsupported, {s.notDone} not done, {t} s" ::
      s.failures.toList.map (s!"  FAIL {·}") ++ s.causes.map fun (why, n) => s!"  {n} unsupported: {why}") ++ "\n")
    h.flush
    rs.modify ((p, s, old.isSome) :: ·)
    worker c h records q rs

-- the model of the book that BOOK names, for runs by the interpreter
def Cfg.ofBook (choices : Bool) : IO Cfg := do
  let B ← Script.book
  let names ← ["Wasm.Value", "Wasm.Heaptype", "Wasm.Engine", "Wasm.Instance", "Wasm.instantiate",
    "Wasm.invoke", "Wasm.get"].mapM fun k => do pure (k, ← resolve B k)
  let engineName := (names.lookup "Wasm.Engine").getD ""
  let some calls := (fieldTypes B engineName).bind (·[3]?)
    | throw (IO.userError s!"{engineName} has no field calls")
  -- the model's fuel per instantiation and invocation, enough for a loop over
  -- a page's 2^16 bytes (memory_grow.wast) and for a million tail calls
  -- (return_call_ref.wast), and its engine (Wasm.Engine): a
  -- memory limit of 2^16 pages, the spec's own limit for 32-bit memories; it
  -- refuses no grow within it and no call (no answers), accepts each module,
  -- as the spec's interpreter does, and chooses by its bits (BITS)
  let bs := if choices then List.replicate 100000 (Form.bool true) else []
  let engine := ctor engineName [bits 64 65536, list [], Form.bool true, list [], list bs]
  pure { B, fuel := Form.nat 16000000, engine, names, calls, choices }

-- the compiled model of the module at wasm, in a process of its own, which ends with its stdin. It
-- has the fuel and the engine of Cfg.ofBook
def Cfg.ofRunner (choices : Bool) (wasm : String) : IO Cfg := do
  let child ← IO.Process.spawn {
    cmd := (← IO.getEnv "BUN").getD "bun", args := #["src/Wasm/tests/runner.ts", wasm],
    stdin := .piped, stdout := .piped }
  let runner : Runner := { input := child.stdin, output := child.stdout }
  pure { runner := some runner, B := Book.mk [] (Book.table 0 []) rfl, fuel := Lab "", engine := Lab "",
         names := [], calls := Lab "", choices }

def main' : IO Unit := do
  let dir ← Script.env "TESTS"
  let only := (← IO.getEnv "ONLY").map (·.splitOn ",")
  let h ← IO.FS.Handle.mk (← Script.env "OUT") .write
  let compiled ← (← IO.getEnv "FORMS").mapM fun forms => do
    let ws := compilerModules (← IO.FS.readBinFile forms).toList
    if ws.isEmpty then throw (IO.userError s!"{forms} holds no module")
    pure ws
  let files := ((← System.FilePath.readDir dir).map (·.path.toString)).qsort (· < ·) |>.toList.filter fun p =>
    p.endsWith ".bin.wast" &&
      (only.map fun ks => ks.any fun k => (System.FilePath.mk p).fileName == some s!"{k}.bin.wast").getD true
  let prior ← match ← IO.getEnv "PRIOR" with
    | some f => do
      if ← System.FilePath.pathExists f then pure (priorTimes (← IO.FS.readFile f)) else pure []
    | none => pure []
  -- by file name, whichever folder the earlier run named
  let name (p : String) : String := (System.FilePath.mk p).fileName.getD p
  let prior := prior.map fun (p, t) => (name p, t)
  let timeOf (p : String) : Nat := ((prior.lookup (name p)).map (· + 1)).getD (2 ^ 62)
  let files := files.toArray.qsort (fun a b => timeOf a > timeOf b) |>.toList
  let records := ((← Script.jobs).getD []).filterMap fun
    | [script, record] => some (script, record)
    | _ => none
  let threads := ((← IO.getEnv "THREADS").bind (·.toNat?)).getD 1
  let q ← IO.mkRef files
  let rs ← IO.mkRef ([] : List (String × St × Bool))
  let choices := (← IO.getEnv "BITS") == some "1"
  let cs ← match ← IO.getEnv "RUNNER" with
    | some wasm => (List.range (max threads 1)).mapM fun _ => Cfg.ofRunner choices wasm
    | none => do pure (List.replicate (max threads 1) (← Cfg.ofBook choices))
  let tasks ← cs.mapM fun c => IO.asTask (worker c h records q rs) .dedicated
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => throw e
  let mut total : St := {}
  for (_, s, _) in (← rs.get).toArray.qsort (fun a b => a.1 < b.1) do
    total := { total with pass := total.pass + s.pass, fail := total.fail + s.fail,
                          unsupported := total.unsupported + s.unsupported, notDone := total.notDone + s.notDone,
                          causes := s.causes.foldl (fun cs (why, n) => bump cs why n) total.causes,
                          forms := (total.forms ++ s.forms).eraseDups }
  h.putStrLn s!"ALL: {total.pass} passed, {total.fail} failed, {total.unsupported} unsupported, {total.notDone} not done"
  h.putStrLn s!"KEPT: {((← rs.get).filter (·.2.2)).length} of {files.length} scripts, from the records of earlier runs"
  for (why, n) in total.causes do h.putStrLn s!"UNSUPPORTED {n}: {why}"
  if let some ws := compiled then
    let ks := ws.map coded
    let image := decided.flatMap fun f => u32Widths.map fun w => (Form.leb f 0 w).show
    let emitted := (ks.flatMap fun k =>
      if k.funcs.isEmpty then ["?"] else (k.module ++ k.funcs.flatten).map Form.show).eraseDups ++ image
    let notRun := emitted.filter (!total.forms.contains ·)
    h.putStrLn s!"FORMS: {emitted.length} that the compiler emits, not run by a passing test: {notRun}"
  h.flush

#eval main'
