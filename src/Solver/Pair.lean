import Joining.Generated.Pair
import Solver.Whole.Program

-- Pair
-- ====
--
-- The pair that runs. bin/seed.wasm writes three modules: w for a book bk; v for the coordinator, the program of
-- src/coordinator.bend; and one for the program of src/pair.bend, which makes main and the helpers of bk's pair. A host runs
-- the pair (src/Targets/Pair/Model/raw.bend says what it does). The laws of the pair that ships
-- (src/Targets/Pair/proofs/trusted.bend) are about the coordinator's code in the book of src/main.bend, which --verdict
-- accepts, and ask one thing of v: on the inputs that it answered, its session says what the main of the coordinator says.
-- That is what this file proves: the model of WASM runs v as the program (wasm_is_right), this run is one of the program in
-- Lean (Turns.lean), and the program's defs are those of main.bend's book (Pair.missing, which
-- src/Joining/scripts/Trusted.lean checks). So what a host gets from the pair is what the book bk gives (trusted_pair).

open Quan Term

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Pair

open Supersolver.Link

variable {B S : Book}

-- The programs
-- ------------
--
-- As for the front end (src/Solver/Front.lean): the names of a program and those of main.bend's book are found by a walk of
-- both, and the defs are compared under the names that it gives.

-- the mains of src/coordinator.bend and of src/pair.bend, in main.bend's book, and the constructor with which the first asks
def runName : String := "Targets_2f_Pair_2f_live_3a_run"
def makerName : String := "pair_3a_main"
def doName : String := "Targets_2f_Pair_2f_live_3a_Do"

-- the program S with the names that main.bend's book has for its defs
def there (s1 s2 : Std.HashMap String String) (S : Book) : Book := Rename.book (other s2) (Rename.book (other s1) S)

-- whether a book has a def of this name
def has (R : Book) (k : String) : Bool := (Book.get R k).isSome

-- S is a part of B, under these names: it has a main, which is the def m of B, each of its defs is B's, and it has each def that it names
structure In (B S : Book) (m : String) (s1 s2 : Std.HashMap String String) : Prop where
  ok1 : swaps s1 = true
  ok2 : swaps s2 = true
  start : (Book.get S "main").isSome = true
  main : other s2 (other s1 "main") = m
  closed : (there s1 s2 S).closed (has (there s1 s2 S)) = true
  defs : ∀ k d, Book.get (there s1 s2 S) k = some d → Book.get B k = some d

-- the renamings that the walk finds
def swap1 (B S : Book) (m : String) : Std.HashMap String String := first (namesIn B S.defs [("main", m)])
def swap2 (B S : Book) (m : String) : Std.HashMap String String := second (namesIn B S.defs [("main", m)])

-- what keeps S from being such a part of B
def off (B S : Book) (m : String) : List String :=
  let (s1, s2) := (swap1 B S m, swap2 B S m)
  need (swaps s1) "names of the program" ++ (need (swaps s2) "names of the program in main.bend's book" ++
  (need ((Book.get S "main").isSome && other s2 (other s1 "main") == m) "the program's main" ++
  (need ((there s1 s2 S).closed (has (there s1 s2 S))) "a def that the program names" ++
  lacks B s2 ((S.defs.map (Rename.defn (other s1))).map (Rename.defn (other s2))))))

-- what trusted_pair asks of main.bend's book B about the coordinator C and the program M of src/pair.bend
def missing (B C M : Book) : List String :=
  off B C runName ++ (need (other (swap2 B C runName) (other (swap1 B C runName) "Do") == doName) "the coordinator's Do" ++ off B M makerName)

theorem in_of (h : off B S m = []) : In B S m (swap1 B S m) (swap2 B S m) := by
  simp only [off, List.append_eq_nil_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h3 := need_nil h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact ⟨need_nil h1, need_nil h2, h3.1, h3.2, need_nil h4, get_contains (lacks_nil h5)⟩

-- a term of B under the names of the program
def back (s1 s2 : Std.HashMap String String) (t : Term) : Term := Rename.term (other s1) (Rename.term (other s2) t)

section
variable {s1 s2 : Std.HashMap String String} (h : In B S m s1 s2)
include h

theorem back_name : ∀ s ∈ fixed, other s1 (other s2 s) = s := fun s hs => by
  rw [swaps_fixed h.ok2 s hs, swaps_fixed h.ok1 s hs]

theorem back_bytes : back s1 s2 (bytes p) = bytes p := by
  rw [back, term_bytes (swaps_fixed h.ok2), term_bytes (swaps_fixed h.ok1)]

theorem back_app : back s1 s2 (App q f x) = App q (back s1 s2 f) (back s1 s2 x) := rfl

theorem back_main : back s1 s2 (Ref m) = Ref "main" := by
  have e : other s1 (other s2 m) = "main" := by
    rw [← h.main, (swaps_ok h.ok2).inv, (swaps_ok h.ok1).inv]
  simp only [back, Rename.term, e]

-- a run in B of a term that names only defs of the program is a run of the program
theorem down (ht : t.refsIn (has (there s1 s2 S)) = true) (r : Runs B t u) :
    Runs S (back s1 s2 t) (back s1 s2 u) ∧ u.refsIn (has (there s1 s2 S)) = true := by
  obtain ⟨n, s, hv⟩ := r
  have hg : ∀ k, has (there s1 s2 S) k = true → Book.get (there s1 s2 S) k = Book.get B k := fun k hk => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
    rw [hd, h.defs k d hd]
  have hb : ∀ k d, Book.get B k = some d → has (there s1 s2 S) k = true → d.v.refsIn (has (there s1 s2 S)) = true := fun k d hd hk =>
    closed_bodies h.closed k d ((hg k hk).trans hd) hk
  obtain ⟨s', hr⟩ := s.keep hg hb ht
  have r : Runs (there s1 s2 S) t u := ⟨n, s', Value.keep hg hv hr⟩
  exact ⟨(Rename.runs_iff' (swaps_ok h.ok1)).1 ((Rename.runs_iff' (swaps_ok h.ok2)).1 r), hr⟩

-- its main is one of its defs
theorem main_in : has (there s1 s2 S) m = true := by
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 h.start
  have e1 : other s2 m = other s1 "main" := by rw [← h.main, (swaps_ok h.ok2).inv]
  simp only [has, there]
  rw [Rename.get_book (swaps_ok h.ok2), e1, Rename.get_book (swaps_ok h.ok1), (swaps_ok h.ok1).inv, hd']
  rfl

end

-- The defs of the statement
-- -------------------------

-- a helper of a pair, on WASM or on SPIR-V: the names that proofs/trusted.bend gives to what the laws of its pair speak of
structure Side where
  driver : String
  size : String
  sizeOf : String
  isOpen : String
  isEnough : String
  ship : String
  stop : String
  answered : String
  heard : String
  one : String
  two : String
  three : String
  four : String
  ships : String
  enough : String

def wasmSide : Side where
  driver := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Driver"
  size := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Size"
  sizeOf := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.size"
  isOpen := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.is__open"
  isEnough := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.is__enough"
  ship := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.ship"
  stop := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.stop"
  answered := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.answered"
  heard := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.heard"
  one := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.One"
  two := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Two"
  three := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Three"
  four := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Four"
  ships := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Ships"
  enough := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.enough"

def spirvSide : Side where
  driver := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Driver"
  size := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Size"
  sizeOf := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.size"
  isOpen := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.is__open"
  isEnough := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.is__enough"
  ship := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.ship"
  stop := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.stop"
  answered := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.answered"
  heard := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.heard"
  one := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.One"
  two := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Two"
  three := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Three"
  four := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Four"
  ships := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Ships"
  enough := "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.enough"

-- the outcome of a run that its fuel does not end
def notDone : Term := ctor "Targets_2f_shared_2f_outcome_3a_Outcome.not__done" []

def call10 (k : String) (f g v e w a b i rs d : Nat) : Term :=
  spine (Ref k) [(Q2, Var f), (Q2, Var g), (Q2, Var v), (Q2, Var e), (Q2, Var w), (Q2, Var a), (Q2, Var b), (Q2, Var i), (Q2, Var rs), (Q2, Var d)]
def call7 (k : String) (f w a b i rs d : Nat) : Term :=
  spine (Ref k) [(Q2, Var f), (Q2, Var w), (Q2, Var a), (Q2, Var b), (Q2, Var i), (Q2, Var rs), (Q2, Var d)]

-- one run of a pair. v: the module of its coordinator, with the fuel g on the engine e; w: the ordinary module; a: main; b: the
-- helper. i, rs: the input, and the answers to the requests; d: the driver, which has the engines of w and of a, the machine of
-- b, and what the clocks showed; f: the fuel of each step
structure Run where
  f : Nat
  g : Nat
  v : List UInt8
  e : Engine
  w : List UInt8
  a : List UInt8
  b : List UInt8
  i : List UInt8
  rs : List (List UInt8)
  d : Term

def Run.at (r : Run) (k : String) : Term :=
  spine (Ref k) [(Q2, Form.nat r.f), (Q2, Form.nat r.g), (Q2, bytes r.v), (Q2, engineOf r.e), (Q2, bytes r.w), (Q2, bytes r.a), (Q2, bytes r.b),
    (Q2, bytes r.i), (Q2, Form.texts r.rs), (Q2, r.d)]

-- the inputs that the coordinator has to answer in this run when it never stops
def Run.heard (r : Run) (k : String) : Term :=
  spine (Ref k) [(Q2, Form.nat r.f), (Q2, bytes r.w), (Q2, bytes r.a), (Q2, bytes r.b), (Q2, bytes r.i), (Q2, Form.texts r.rs), (Q2, r.d)]

-- are_few(as): the inputs as are at most 4,294,967,295
def fewOf (as : Term) : Term := App Q1 (Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_are__few") as

-- what the main of the coordinator says to the inputs as, and what the module v says
def mainSaid (as : Term) : Term := App Q1 (Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_Main.said") as
def moduleSaid (g v e as : Term) : Term :=
  App Q1 (App Q2 (App Q2 (App Q2 (Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_Module.said") g) v) e) as
def liveSaid (as t : Term) : Term := App Q1 (App Q1 (Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_Live.said") as) t
def givesOf (p i rs ns : Term) : Term := spine (Ref "Session_2f_impl_3a_Session.gives") [(Q1, p), (Q1, i), (Q1, rs), (Q1, ns)]
def bookGives (p as ns : Term) : Term := App Q1 (App Q1 (App Q2 (Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_Book.gives") p) as) ns

-- Part.write(x, r) of src/pair.bend: the size of x as a U32, x, and then r
def partOf (x r : Term) : Term := App Q1 (App Q2 (Ref "pair_3a_Part.write") x) r

-- the bytes of main a, of its helper b on WASM and of its helper c on SPIR-V, each after its size
def filesOf (a b c : List UInt8) : Term := partOf (bytes a) (partOf (bytes b) (partOf (bytes c) (ctor "Nil" [])))

-- The types
-- ---------

def bytesType : Term := Ref "Targets_2f_shared_2f_target_3a_Bytes"
def textsType : Term := Ref "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Bs"
def engineType : Term := Ref "Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.Engine"
def traceType : Term := Ref "Session_2f_impl_3a_Session.Trace"
def saidType : Term := Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_Said"
def liveType : Term := Ref "Targets_2f_Pair_2f_live_3a_Live"
def pagesType : Term := App Q1 (Ref "Word") (Form.nat 64)
def traceOrNone : Term := App Q0 (App Q0 (Ref "Maybe") (Lab "Q2")) traceType
def ofTrace (t : Term) : Term := App Q1 (Ref "Targets_2f_shared_2f_target_3a_Outcome.of") t
def pairOf (X Y : Term) : Term := App Q0 (App Q0 (Ref "Pair") X) Y

-- the laws of the pair w, a, b of the book p, where p, b, a and w are the variables 0 to 3
def Side.oneLaw (m : Side) : Term :=
  All Q2 (Ref "Nat") (All Q2 (Ref "Nat") (All Q2 bytesType (All Q2 engineType (All Q2 bytesType (All Q2 textsType (All Q2 (Ref m.driver) (All Q2 traceType
    (All Q2 (Eql (fewOf (call10 m.answered 7 6 5 4 11 10 9 3 2 1)) (Form.bool true) (Ref "Bool"))
    (All Q2 (Eql (mainSaid (call10 m.answered 8 7 6 5 12 11 10 4 3 2)) (moduleSaid (Var 7) (Var 6) (Var 5) (call10 m.answered 8 7 6 5 12 11 10 4 3 2)) saidType)
    (All Q2 (Eql (call10 m.ship 9 8 7 6 13 12 11 5 4 3) (ofTrace (Var 2)) outcomeType)
    (sigmaOf (Lab "Q1") (Lab "Q1") listNats (Lam Q0 (Eql (givesOf (Var 12) (Var 7) (Var 6) (Var 0)) (Form.some (Var 4)) traceOrNone)))))))))))))

def Side.twoLaw (m : Side) : Term :=
  All Q2 bytesType (All Q2 textsType (All Q2 listNats (All Q2 traceType (All Q2 (Ref m.size)
    (All Q2 (Eql (givesOf (Var 5) (Var 4) (Var 3) (Var 2)) (Form.some (Var 1)) traceOrNone)
    (sigmaOf (Lab "Q1") (Lab "Q1") (Ref "Nat") (Lam Q0 (All Q2 (Ref "Nat") (All Q2 bytesType (All Q2 engineType (All Q2 (Ref m.driver)
      (All Q2 (Eql (App Q1 (Ref m.sizeOf) (Var 0)) (Var 6) (Ref m.size))
      (All Q2 (Eql (fewOf (call10 m.answered 5 4 3 2 15 14 13 11 10 1)) (Form.bool true) (Ref "Bool"))
      (All Q2 (Eql (mainSaid (call10 m.answered 6 5 4 3 16 15 14 12 11 2)) (moduleSaid (Var 5) (Var 4) (Var 3) (call10 m.answered 6 5 4 3 16 15 14 12 11 2)) saidType)
      (eitherOf (Lab "Q1") (Lab "Q1")
        (pairOf (Eql (call10 m.ship 7 6 5 4 17 16 15 13 12 3) notDone outcomeType) (Eql (call10 m.stop 7 6 5 4 17 16 15 13 12 3) notDone outcomeType))
        (eitherOf (Lab "Q1") (Lab "Q1") (Eql (call10 m.ship 7 6 5 4 17 16 15 13 12 3) (ofTrace (Var 10)) outcomeType)
          (Eql (App Q1 (Ref "Targets_2f_Wasm_2f_spec_3a_Outcome.is__limit") (call10 m.ship 7 6 5 4 17 16 15 13 12 3)) (Form.bool true) (Ref "Bool"))))))))))))))))))

def Side.threeLaw (m : Side) : Term :=
  All Q2 bytesType (All Q2 textsType (All Q2 listNats (All Q2 traceType (All Q2 (Ref m.size)
    (All Q2 (Eql (givesOf (Var 5) (Var 4) (Var 3) (Var 2)) (Form.some (Var 1)) traceOrNone)
    (All Q2 (Eql (App Q1 (spine (Ref m.isEnough) [(Q2, Var 6), (Q2, Var 5), (Q2, Var 4), (Q2, Var 3)]) (Var 1)) (Form.bool true) (Ref "Bool"))
    (sigmaOf (Lab "Q1") (Lab "Q1") (Ref "Nat") (Lam Q0 (All Q2 (Ref "Nat") (All Q2 bytesType (All Q2 engineType (All Q2 (Ref m.driver)
      (All Q2 (Eql (App Q1 (Ref m.sizeOf) (Var 0)) (Var 7) (Ref m.size))
      (All Q2 (Eql (App Q1 (Ref m.isOpen) (Var 1)) (Form.bool true) (Ref "Bool"))
      (All Q2 (Eql (fewOf (call10 m.answered 6 5 4 3 17 16 15 13 12 2)) (Form.bool true) (Ref "Bool"))
      (All Q2 (Eql (mainSaid (call10 m.answered 7 6 5 4 18 17 16 14 13 3)) (moduleSaid (Var 6) (Var 5) (Var 4) (call10 m.answered 7 6 5 4 18 17 16 14 13 3)) saidType)
      (eitherOf (Lab "Q1") (Lab "Q1")
        (pairOf (Eql (call10 m.ship 8 7 6 5 19 18 17 15 14 4) notDone outcomeType) (Eql (call10 m.stop 8 7 6 5 19 18 17 15 14 4) notDone outcomeType))
        (Eql (call10 m.ship 8 7 6 5 19 18 17 15 14 4) (ofTrace (Var 12)) outcomeType))))))))))))))))))

def Side.fourLaw (m : Side) : Term :=
  All Q2 (Ref "Nat") (All Q2 (Ref "Nat") (All Q2 bytesType (All Q2 engineType (All Q2 bytesType (All Q2 textsType (All Q2 (Ref m.driver)
    (All Q2 (Eql (fewOf (call10 m.answered 6 5 4 3 10 9 8 2 1 0)) (Form.bool true) (Ref "Bool"))
    (All Q2 (Eql (mainSaid (call10 m.answered 7 6 5 4 11 10 9 3 2 1)) (moduleSaid (Var 6) (Var 5) (Var 4) (call10 m.answered 7 6 5 4 11 10 9 3 2 1)) saidType)
    (All Q2 (Eql (call10 m.ship 8 7 6 5 12 11 10 4 3 2) unsupported outcomeType) (Ref "Empty"))))))))))

def Side.shipsLaw (m : Side) : Term :=
  let xs : List Arg := [(Q2, Var 3), (Q2, Var 2), (Q2, Var 1), (Q2, Var 0)]
  pairOf (spine (Ref m.one) xs) (pairOf (spine (Ref m.two) xs) (pairOf (spine (Ref m.three) xs) (spine (Ref m.four) [(Q2, Var 3), (Q2, Var 2), (Q2, Var 1)])))

def Side.answeredLaw (m : Side) : Term :=
  All Q2 (Ref "Nat") (All Q2 (Ref "Nat") (All Q2 bytesType (All Q2 engineType (All Q2 bytesType (All Q2 bytesType (All Q2 bytesType (All Q2 bytesType
    (All Q2 textsType (All Q2 (Ref m.driver) textsType)))))))))

def Side.heardLaw (m : Side) : Term :=
  All Q2 (Ref "Nat") (All Q2 bytesType (All Q2 bytesType (All Q2 bytesType (All Q2 bytesType (All Q2 textsType (All Q2 (Ref m.driver) textsType))))))

-- there is a fuel with which the module v of a book q does not stop for want of it, in a run in which q gives a trace
def Side.enoughLaw (m : Side) : Term :=
  All Q2 (Ref "Nat") (All Q2 bytesType (All Q2 bytesType
    (All Q2 (Eql (App Q2 (App Q1 (Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") (Var 2)) (Var 1)) (Var 0) bytesType)
    (All Q2 (Ref "Nat") (All Q2 bytesType (All Q2 bytesType (All Q2 bytesType (All Q2 bytesType (All Q2 textsType (All Q2 (Ref m.driver) (All Q2 pagesType
    (All Q2 listNats (All Q2 traceType (All Q2 (Eql (bookGives (Var 12) (call7 m.heard 9 8 7 6 5 4 3) (Var 1)) (Form.some (Var 0)) traceOrNone)
    (sigmaOf (Lab "Q1") (Lab "Q1") (Ref "Nat") (Lam Q0 (All Q2 engineType
      (All Q2 (Eql (App Q1 (Ref "Targets_2f_Wasm_2f_spec_3a_Engine.pages") (Var 0)) (Var 5) pagesType)
      (All Q2 (Eql (call10 m.stop 13 2 15 1 12 11 10 9 8 7) notDone outcomeType) (Ref "Empty"))))))))))))))))))))

-- the defs of B whose types or bodies these are
structure Side.Holds (m : Side) (B : Book) : Prop where
  one : ∃ d, Book.get B m.one = some d ∧ (spine d.v [(Q2, Var 3), (Q2, Var 2), (Q2, Var 1), (Q2, Var 0)]).betas.betas = m.oneLaw
  two : ∃ d, Book.get B m.two = some d ∧ (spine d.v [(Q2, Var 3), (Q2, Var 2), (Q2, Var 1), (Q2, Var 0)]).betas.betas = m.twoLaw
  three : ∃ d, Book.get B m.three = some d ∧ (spine d.v [(Q2, Var 3), (Q2, Var 2), (Q2, Var 1), (Q2, Var 0)]).betas.betas = m.threeLaw
  four : ∃ d, Book.get B m.four = some d ∧ (spine d.v [(Q2, Var 3), (Q2, Var 2), (Q2, Var 1)]).betas.betas = m.fourLaw
  ships : ∃ d, Book.get B m.ships = some d ∧ (spine d.v [(Q2, Var 3), (Q2, Var 2), (Q2, Var 1), (Q2, Var 0)]).betas.betas = m.shipsLaw
  answered : ∃ d, Book.get B m.answered = some d ∧ d.T = m.answeredLaw
  heard : ∃ d, Book.get B m.heard = some d ∧ d.T = m.heardLaw
  enough : ∃ d, Book.get B m.enough = some d ∧ d.T = m.enoughLaw

-- What is asked of main.bend's book
-- ---------------------------------

-- the laws, and what ties the words of the statement to their types: a def of each of these types, whatever its body
def pairLaw : Law := ⟨pairVersion, «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_pairs__are__right»⟩
def pairLaws : List Law :=
  [pairLaw, ⟨[], «pairVersion.Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.run__session»⟩,
   ⟨[], «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.answered»⟩, ⟨[], «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.heard»⟩,
   ⟨[], «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.enough»⟩,
   ⟨[], «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.answered»⟩, ⟨[], «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.heard»⟩,
   ⟨[], «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.enough»⟩]

section
variable (hL : ∀ l ∈ pairLaws, l.missing B = [])
include hL

theorem defs_of : Contains B pairVersion := Law.holds (l := pairLaw) (hL pairLaw (by simp [pairLaws]))

theorem type_of {k : String × Term} (hm : (⟨[], k⟩ : Law) ∈ pairLaws) : ∃ d, Book.get B k.1 = some d ∧ d.T = k.2 := Law.get (hL _ hm)

theorem wasm_holds : wasmSide.Holds B where
  one := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.One» (by simp [pairVersion]), by rfl⟩
  two := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Two» (by simp [pairVersion]), by rfl⟩
  three := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Three» (by simp [pairVersion]), by rfl⟩
  four := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Four» (by simp [pairVersion]), by rfl⟩
  ships := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.Ships» (by simp [pairVersion]), by rfl⟩
  answered := type_of hL (k := «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.answered») (by simp [pairLaws])
  heard := type_of hL (k := «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.heard») (by simp [pairLaws])
  enough := type_of hL (k := «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Wasm.enough») (by simp [pairLaws])

theorem spirv_holds : spirvSide.Holds B where
  one := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.One» (by simp [pairVersion]), by rfl⟩
  two := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Two» (by simp [pairVersion]), by rfl⟩
  three := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Three» (by simp [pairVersion]), by rfl⟩
  four := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Four» (by simp [pairVersion]), by rfl⟩
  ships := ⟨_, defs_of hL «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.Ships» (by simp [pairVersion]), by rfl⟩
  answered := type_of hL (k := «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.answered») (by simp [pairLaws])
  heard := type_of hL (k := «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.heard») (by simp [pairLaws])
  enough := type_of hL (k := «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Spirv.enough») (by simp [pairLaws])

end

-- Values
-- ------

-- a def of the statement
theorem pd (hV : Contains B pairVersion) (d : Def) (h : d ∈ pairVersion := by simp [pairVersion]) : Book.get B d.k = some d := hV d h

-- a call goes to its leaf, whatever the forms of its arguments
theorem to_leaf (cl : Book.Closed B) (hk : Book.get B k = some d) (e : leaf d.v [] xs = u) : Pars B (spine (Ref k) xs) u :=
  e ▸ pars_leaf cl hk

section
variable (hB : Trusted B) (cl : Book.Closed B) (hV : Contains B pairVersion)
include hB cl hV

theorem has_input : Has B (bytes x) bytesType :=
  have h := pd hV «pairVersion.Targets_2f_shared_2f_target_3a_Bytes»
  (has_bytes hB.types cl).at ⟨_, .refl, .step (.delta h (cl _ _ h)) .refl⟩

theorem texts_conv : Conv B (listOf listBytes) textsType := by
  have h := pd hV «pairVersion.Targets_2f_shared_2f_target_3a_Bytes»
  have h' := pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Bs»
  exact ⟨_, .refl, .step (.delta h' (cl _ _ h')) (.step (.app par_refl (.delta h (cl _ _ h))) .refl)⟩

theorem has_inputs : Has B (Form.texts xs) textsType := (has_texts hB.types cl).at (texts_conv hB cl hV)

end

-- a closed value of List<&2, List<&2, Word(8n)>> is a list of lists of bytes
theorem canon_texts (wt : Book.WellTyped B) (hT : Contains B baseTypes) (cl : Book.Closed B)
    (v : Value B l) (h : Typed B [] l (listOf listBytes)) : ∃ rs, l = Form.texts rs := by
  obtain ⟨xs, rfl, hx⟩ := canon_list wt hT cl (fun _ => by simp [listBytes, word8, Term.sub]) v h
  clear v h
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨b, rfl⟩ := canon_bytes wt hT cl (hx x (by simp)).1 (hx x (by simp)).2
    obtain ⟨rs, e⟩ := ih fun y hy => hx y (by simp [hy])
    exact ⟨b :: rs, by simp only [Form.texts, List.map_cons, list] at *; rw [e]⟩

-- a closed value of Outcome is a trace, or one of the failures
theorem canon_outcome (hc : Book.Sound B) (hB : Trusted B) (v : Value B o) (h : Has B o outcomeType) :
    (∃ tr, o = outcomeOf tr) ∨ ∃ k ∈ failures, o = ctor ("Targets_2f_shared_2f_outcome_3a_Outcome." ++ k) [] := by
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have h1 := hB.sessions «sessionVersion.Targets_2f_shared_2f_outcome_3a_Outcome» (by simp [sessionVersion])
  have h2 := hB.sessions «sessionVersion.Targets_2f_shared_2f_outcome_3a_Outcome.arms» (by simp [sessionVersion])
  rcases outcome_cases hc hB v h with ⟨x, rfl | rfl⟩ | i
  · obtain ⟨a, b, e, -, hb⟩ := canon_sig wt v h.typed ⟨_, .step (.delta h1 (cl _ _ h1)) .refl, .refl⟩
    cases e
    have ⟨-, vb⟩ := value_tup v
    have p := pars_leaf (xs := [(Q1, Lab "Targets_2f_shared_2f_outcome_3a_Outcome.halt")]) cl h2
    simp [«sessionVersion.Targets_2f_shared_2f_outcome_3a_Outcome.arms», leaf, Term.spine, Term.sub] at p
    simp only [Term.inst, Term.sub, Subst.one] at hb
    obtain ⟨r, y, rfl, hr, hy⟩ := canon_sig wt vb hb ⟨_, p, .refl⟩
    have ⟨vr, vy⟩ := value_tup vb
    obtain ⟨rs, rfl⟩ := canon_texts wt hB.types cl (vr rfl) hr
    simp only [Term.inst, Term.sub, Subst.one, sub_nat] at hy
    obtain ⟨z, u, rfl, hz, hu⟩ := canon_sig wt vy hy crefl
    have ⟨vz, vu⟩ := value_tup vy
    obtain ⟨bs, rfl⟩ := canon_bytes wt hB.types cl (vz rfl) hz
    simp only [Term.inst, Term.sub] at hu
    rw [canon_unit wt vu hu crefl]
    exact .inl ⟨.halt rs bs, rfl⟩
  · obtain ⟨a, b, e, -, hb⟩ := canon_sig wt v h.typed ⟨_, .step (.delta h1 (cl _ _ h1)) .refl, .refl⟩
    cases e
    have ⟨-, vb⟩ := value_tup v
    have p := pars_leaf (xs := [(Q1, Lab "Targets_2f_shared_2f_outcome_3a_Outcome.yield")]) cl h2
    simp [«sessionVersion.Targets_2f_shared_2f_outcome_3a_Outcome.arms», leaf, Term.spine, Term.sub] at p
    simp only [Term.inst, Term.sub, Subst.one] at hb
    obtain ⟨r, u, rfl, hr, hu⟩ := canon_sig wt vb hb ⟨_, p, .refl⟩
    have ⟨vr, vu⟩ := value_tup vb
    obtain ⟨rs, rfl⟩ := canon_texts wt hB.types cl (vr rfl) hr
    simp only [Term.inst, Term.sub] at hu
    rw [canon_unit wt vu hu crefl]
    exact .inl ⟨.yield rs, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 i
    exact .inr ⟨k, hk, rfl⟩

-- What a program says
-- -------------------

-- the words of a trace: its requests, and its end when it has one (Model/shipped.bend's words)
def asksOf (q : List UInt8) : Term := ctor "Targets_2f_Pair_2f_Model_2f_follows_3a_Said.asks" [bytes q]
def endsOf (o : List UInt8) : Term := ctor "Targets_2f_Pair_2f_Model_2f_follows_3a_Said.ends" [outcomeOf (.halt [] o)]
def saidOf : Trace → Term
  | .halt rs o => list (rs.map asksOf ++ [endsOf o])
  | .yield rs => list (rs.map asksOf)

theorem said_cons : saidOf (Turns.cons r tr) = Tup Q1 (Lab "Con") (Tup Q1 (asksOf r) (Tup Q1 (saidOf tr) (Lab "()"))) := by
  cases tr <;> rfl

section
variable (cl : Book.Closed B) (hV : Contains B pairVersion)
include cl hV

theorem asks_pars : Pars B (App Q1 (App Q1 (Ref "Targets_2f_Pair_2f_Model_2f_shipped_3a_asks") (Form.texts rs)) (list es)) (list (rs.map asksOf ++ es)) := by
  have hk := pd hV «pairVersion.Targets_2f_Pair_2f_Model_2f_shipped_3a_asks»
  induction rs with
  | nil =>
    exact to_leaf (xs := [(Q1, Form.texts []), (Q1, list es)]) cl hk (by simp [«pairVersion.Targets_2f_Pair_2f_Model_2f_shipped_3a_asks», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_nil])
  | cons r rs ih =>
    have p := pars_leaf (xs := [(Q1, Form.texts (r :: rs)), (Q1, list es)]) cl hk
    have e : leaf «pairVersion.Targets_2f_Pair_2f_Model_2f_shipped_3a_asks».v [] [(Q1, Form.texts (r :: rs)), (Q1, list es)] =
        Tup Q1 (Lab "Con") (Tup Q1 (asksOf r) (Tup Q1 (App Q1 (App Q1 (Ref "Targets_2f_Pair_2f_Model_2f_shipped_3a_asks") (Form.texts rs)) (list es)) (Lab "()"))) := by
      simp [«pairVersion.Targets_2f_Pair_2f_Model_2f_shipped_3a_asks», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_cons, asksOf, ctor]
    exact pars_trans (by rw [e] at p; exact p) (pars_tup .refl (pars_tup .refl (pars_tup ih .refl)))

-- words(o) of a trace
theorem words_pars : Pars B (App Q1 (Ref "Targets_2f_Pair_2f_Model_2f_shipped_3a_words") (outcomeOf tr)) (saidOf tr) := by
  have hk := pd hV «pairVersion.Targets_2f_Pair_2f_Model_2f_shipped_3a_words»
  cases tr with
  | halt rs o =>
    have p := pars_leaf (xs := [(Q1, outcomeOf (.halt rs o))]) cl hk
    have e : leaf «pairVersion.Targets_2f_Pair_2f_Model_2f_shipped_3a_words».v [] [(Q1, outcomeOf (.halt rs o))] =
        App Q1 (App Q1 (Ref "Targets_2f_Pair_2f_Model_2f_shipped_3a_asks") (Form.texts rs)) (list [endsOf o]) := by
      simp [«pairVersion.Targets_2f_Pair_2f_Model_2f_shipped_3a_words», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, outcomeOf, endsOf, ctor, list, Turns.texts_nil]
    exact pars_trans (by rw [e] at p; exact p) (asks_pars cl hV)
  | yield rs =>
    have p := pars_leaf (xs := [(Q1, outcomeOf (.yield rs))]) cl hk
    have e : leaf «pairVersion.Targets_2f_Pair_2f_Model_2f_shipped_3a_words».v [] [(Q1, outcomeOf (.yield rs))] =
        App Q1 (App Q1 (Ref "Targets_2f_Pair_2f_Model_2f_shipped_3a_asks") (Form.texts rs)) (list []) := by
      simp [«pairVersion.Targets_2f_Pair_2f_Model_2f_shipped_3a_words», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, outcomeOf, ctor, list]
    simpa [saidOf] using pars_trans (by rw [e] at p; exact p) (asks_pars cl hV (es := []))

-- Session.said(o, as): of a trace its words, and of a failure what main says
theorem session_trace : Pars B (App Q2 (App Q1 (Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said") (outcomeOf tr)) as) (saidOf tr) := by
  have p := pars_leaf (xs := [(Q1, outcomeOf tr), (Q2, as)]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said»)
  have e : leaf «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said».v [] [(Q1, outcomeOf tr), (Q2, as)] =
      App Q1 (Ref "Targets_2f_Pair_2f_Model_2f_shipped_3a_words") (outcomeOf tr) := by
    cases tr <;> simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, outcomeOf, ctor]
  exact pars_trans (by rw [e] at p; exact p) (words_pars cl hV)

theorem session_failure (h : k ∈ failures) :
    Pars B (App Q2 (App Q1 (Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said") (ctor ("Targets_2f_shared_2f_outcome_3a_Outcome." ++ k) [])) as) (mainSaid as) := by
  have p := pars_leaf (xs := [(Q1, ctor ("Targets_2f_shared_2f_outcome_3a_Outcome." ++ k) []), (Q2, as)]) cl
    (pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said»)
  have e : leaf «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said».v [] [(Q1, ctor ("Targets_2f_shared_2f_outcome_3a_Outcome." ++ k) []), (Q2, as)] =
      mainSaid as := by
    simp only [failures, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, ctor, mainSaid]
  rw [e] at p
  exact p

theorem main_nil : Pars B (mainSaid (Form.texts [])) (list []) := by
  exact to_leaf (xs := [(Q1, Form.texts [])]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Main.said») (by simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Main.said», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_nil, list, ctor])

theorem main_cons : Pars B (mainSaid (Form.texts (x :: xs))) (liveSaid (Form.texts xs) (App Q1 (Ref runName) (bytes x))) := by
  exact to_leaf (xs := [(Q1, Form.texts (x :: xs))]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Main.said») (by simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Main.said», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_cons, liveSaid, runName])

theorem module_nil : Pars B (moduleSaid g v e (Form.texts [])) (list []) := by
  exact to_leaf (xs := [(Q2, g), (Q2, v), (Q2, e), (Q1, Form.texts [])]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Module.said») (by simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Module.said», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_nil, list, ctor])

theorem module_cons : Pars B (moduleSaid (Form.nat g) (bytes v) (engineOf e) (Form.texts (x :: xs)))
    (App Q2 (App Q1 (Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said") (sessionRun g v x xs e)) (Form.texts (x :: xs))) := by
  exact to_leaf (xs := [(Q2, Form.nat g), (Q2, bytes v), (Q2, engineOf e), (Q1, Form.texts (x :: xs))]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Module.said») (by simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Module.said», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_cons, sessionRun,
    Target.runOf, wasm])

-- Live.said(as, Do{q, k})
theorem live_last : Pars B (liveSaid (Form.texts []) (ctor doName [bytes q, k])) (saidOf (.yield [q])) := by
  exact to_leaf (xs := [(Q1, Form.texts []), (Q1, ctor doName [bytes q, k])]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Live.said») (by simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Live.said», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_nil, saidOf, asksOf, list, ctor, doName])

theorem live_end (r : Pars B (App Q1 k (bytes x)) (bytes o)) :
    Pars B (liveSaid (Form.texts (x :: xs)) (ctor doName [bytes [], k])) (saidOf (.halt [[]] o)) := by
  have p := pars_leaf (xs := [(Q1, Form.texts (x :: xs)), (Q1, ctor doName [bytes [], k])]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Live.said»)
  have e : leaf «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Live.said».v [] [(Q1, Form.texts (x :: xs)), (Q1, ctor doName [bytes [], k])] =
      Tup Q1 (Lab "Con") (Tup Q1 (asksOf []) (Tup Q1 (Tup Q1 (Lab "Con") (Tup Q1 (Tup Q1 (Lab "Targets_2f_Pair_2f_Model_2f_follows_3a_Said.ends")
        (Tup Q1 (Tup Q1 (Lab "Targets_2f_shared_2f_outcome_3a_Outcome.halt") (Tup Q1 (Form.texts []) (Tup Q1 (App Q1 k (bytes x)) (Lab "()")))) (Lab "()")))
        (Tup Q1 (list []) (Lab "()")))) (Lab "()"))) := by
    simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Live.said», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_nil, Turns.texts_cons,
      Protocol.bytes_nil, asksOf, list, ctor, doName]
  exact pars_trans (by rw [e] at p; exact p) (pars_tup .refl (pars_tup .refl (pars_tup (pars_tup .refl (pars_tup (pars_tup .refl (pars_tup (pars_tup .refl
    (pars_tup .refl (pars_tup r .refl))) .refl)) .refl)) .refl)))

theorem live_next (r : Pars B (liveSaid (Form.texts xs) (App Q1 k (bytes x))) (saidOf tr)) :
    Pars B (liveSaid (Form.texts (x :: xs)) (ctor doName [bytes (c :: cs), k])) (saidOf (Turns.cons (c :: cs) tr)) := by
  have p := pars_leaf (xs := [(Q1, Form.texts (x :: xs)), (Q1, ctor doName [bytes (c :: cs), k])]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Live.said»)
  have e : leaf «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Live.said».v [] [(Q1, Form.texts (x :: xs)), (Q1, ctor doName [bytes (c :: cs), k])] =
      Tup Q1 (Lab "Con") (Tup Q1 (asksOf (c :: cs)) (Tup Q1 (liveSaid (Form.texts xs) (App Q1 k (bytes x))) (Lab "()"))) := by
    simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Live.said», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_cons,
      Protocol.bytes_cons, asksOf, liveSaid, ctor, doName]
  rw [said_cons]
  exact pars_trans (by rw [e] at p; exact p) (pars_tup .refl (pars_tup .refl (pars_tup r .refl)))

-- After(q, Live): the result after an empty request, and a turn after any other one
theorem after_nil : Pars B (App Q1 (App Q1 (Ref "Targets_2f_Pair_2f_talk_3a_After") (bytes [])) liveType) bytesType := by
  exact to_leaf (xs := [(Q1, bytes []), (Q1, liveType)]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_talk_3a_After») (by simp [«pairVersion.Targets_2f_Pair_2f_talk_3a_After», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Protocol.bytes_nil, bytesType])

theorem after_cons : Pars B (App Q1 (App Q1 (Ref "Targets_2f_Pair_2f_talk_3a_After") (bytes (c :: cs))) liveType) liveType := by
  exact to_leaf (xs := [(Q1, bytes (c :: cs)), (Q1, liveType)]) cl (pd hV «pairVersion.Targets_2f_Pair_2f_talk_3a_After») (by simp [«pairVersion.Targets_2f_Pair_2f_talk_3a_After», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Protocol.bytes_cons])

end

-- a closed value of Live is Do{q, k}, and k has the type of the turn after q
theorem canon_live (hc : Book.Sound B) (hB : Trusted B) (hV : Contains B pairVersion) (vv : Value B v) (h : Has B v liveType) :
    ∃ q k, v = ctor doName [bytes q, k] ∧ Has B k (All Q1 bytesType (App Q1 (App Q1 (Ref "Targets_2f_Pair_2f_talk_3a_After") (bytes q)) liveType)) := by
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have h1 := pd hV «pairVersion.Targets_2f_Pair_2f_live_3a_Live»
  have h2 := pd hV «pairVersion.Targets_2f_Pair_2f_live_3a_Live.arms»
  have hb := pd hV «pairVersion.Targets_2f_shared_2f_target_3a_Bytes»
  obtain ⟨a, b, rfl, ha, hb'⟩ := canon_sig wt vv h.typed ⟨_, .step (.delta h1 (cl _ _ h1)) .refl, .refl⟩
  have ⟨va, vb⟩ := value_tup vv
  obtain ⟨j, hj, rfl⟩ := canon_enu wt (va rfl) ha
  simp only [List.mem_singleton] at hj
  subst hj
  simp only [Term.inst, Term.sub, Subst.one] at hb'
  have ⟨_, cb⟩ := tup_inv ⟨h.closed, h.live⟩
  obtain ⟨x, c, rfl, hx, hc'⟩ := canon_sig wt vb hb' ⟨_, .step (.app (.delta h2 (cl _ _ h2)) par_refl) (.step (.hit par_refl) .refl), .refl⟩
  have ⟨vx, vc⟩ := value_tup vb
  have ⟨_, cc⟩ := tup_inv cb
  obtain ⟨q, rfl⟩ := canon_bytes wt hB.types cl (vx rfl) (.conv hx (.conv ⟨_, .step (.delta hb (cl _ _ hb)) .refl, .refl⟩))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, ren_bytes] at hc'
  obtain ⟨k, u, rfl, hk, hu⟩ := canon_sig wt vc hc' crefl
  have ⟨_, vu⟩ := value_tup vc
  have ⟨ck, _⟩ := tup_inv cc
  simp only [Term.inst, Term.sub] at hu
  rw [canon_unit wt vu hu crefl]
  exact ⟨q, k, rfl, ck.1, ck.2, hk⟩

-- The coordinator
-- ---------------

-- the values that a program's turn has, by Turns.turnOf
theorem turn_ask (r : Runs S t (ctor "Do" [bytes q, k])) : ∃ n, Turns.turnOf S n t = some (.ask q k) := by
  obtain ⟨n, s, hv⟩ := r
  refine ⟨n, ?_⟩
  have u : unbytes (ctor "Do" [bytes q, k]) = none := by
    cases h : unbytes (ctor "Do" [bytes q, k]) with
    | none => rfl
    | some bs =>
      have := unbytes_eq h
      cases bs <;> simp [ctor, Protocol.bytes_nil, Protocol.bytes_cons] at this
  unfold Turns.turnOf
  refine Option.bind_eq_some_iff.2 ⟨_, iterate_iff.2 s, ?_⟩
  show (if value S (ctor "Do" [bytes q, k]) then Turns.stopOf (ctor "Do" [bytes q, k]) else none) = _
  rw [if_pos (value_iff.2 hv), Turns.stopOf, u]
  simp [Turns.askOf, ctor, unbytes_bytes]

theorem turn_halt (r : Runs S t (bytes o)) : ∃ n, Turns.turnOf S n t = some (.halt o) := by
  obtain ⟨n, s, hv⟩ := r
  refine ⟨n, ?_⟩
  unfold Turns.turnOf
  refine Option.bind_eq_some_iff.2 ⟨_, iterate_iff.2 s, ?_⟩
  show (if value S (bytes o) then Turns.stopOf (bytes o) else none) = _
  rw [if_pos (value_iff.2 hv), Turns.stopOf, unbytes_bytes]

-- a turn ends in one way, whatever the number of steps, and so do all turns
theorem turn_det (h : Turns.turnOf S n t = some x) (h' : Turns.turnOf S n' t = some y) : x = y := by
  unfold Turns.turnOf at h h'
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v', hv', h'⟩ := Option.bind_eq_some_iff.1 h'
  split at h
  · split at h'
    · rename_i a b
      obtain rfl := Kit.runs_det ⟨n, iterate_iff.1 hv, value_iff.1 a⟩ ⟨n', iterate_iff.1 hv', value_iff.1 b⟩
      exact Option.some.inj (h.symm.trans h')
    · cases h'
  · cases h

theorem run_det (h : Turns.runOf S (Turns.turnOf S n t) xs ns = some tr) (h' : Turns.runOf S (Turns.turnOf S n' t) xs ns' = some tr') : tr = tr' := by
  induction xs generalizing n n' t ns ns' tr tr' with
  | nil =>
    cases a : Turns.turnOf S n t with
    | none => simp [a, Turns.runOf] at h
    | some x =>
      cases b : Turns.turnOf S n' t with
      | none => simp [b, Turns.runOf] at h'
      | some y =>
        obtain rfl := turn_det a b
        cases x <;> simp_all [Turns.runOf]
  | cons x xs ih =>
    cases a : Turns.turnOf S n t with
    | none => simp [a, Turns.runOf] at h
    | some z =>
      cases b : Turns.turnOf S n' t with
      | none => simp [b, Turns.runOf] at h'
      | some y =>
        obtain rfl := turn_det a b
        cases z with
        | halt o => simp_all [Turns.runOf]
        | ask r k =>
          cases ns with
          | nil => simp [a, Turns.runOf] at h
          | cons j ns =>
            cases ns' with
            | nil => simp [b, Turns.runOf] at h'
            | cons j' ns' =>
              simp only [a, Turns.runOf, Option.map_eq_some_iff] at h
              simp only [b, Turns.runOf, Option.map_eq_some_iff] at h'
              obtain ⟨u, hu, rfl⟩ := h
              obtain ⟨u', hu', rfl⟩ := h'
              rw [ih hu hu']

section
variable (hc : Book.Sound B) (hB : Trusted B) (hV : Contains B pairVersion) {s1 s2 : Std.HashMap String String}
  (h : In B S runName s1 s2) (hd : other s2 (other s1 "Do") = doName)
include hc hB hV h hd

-- a turn t of the coordinator, in main.bend's book: the program gives a trace for all inputs xs that come, and Live.said has the
-- words of this trace
theorem told_at (xs : List (List UInt8)) : ∀ t, t.refsIn (has (there s1 s2 S)) = true → Has B t liveType →
    ∃ n ns tr, Turns.runOf S (Turns.turnOf S n (back s1 s2 t)) xs ns = some tr ∧ Pars B (liveSaid (Form.texts xs) t) (saidOf tr) := by
  have cl := hc.2.1
  have du : other s1 (other s2 doName) = "Do" := by rw [← hd, (swaps_ok h.ok2).inv, (swaps_ok h.ok1).inv]
  have un : other s1 (other s2 "()") = "()" := back_name h _ (by simp [fixed])
  induction xs with
  | nil =>
    intro t ht hl
    obtain ⟨v, vv, hv, r, pv⟩ := hl.value hc
    obtain ⟨q, k, rfl, -⟩ := canon_live hc hB hV vv hv
    obtain ⟨r', -⟩ := down h ht r
    have e : back s1 s2 (ctor doName [bytes q, k]) = ctor "Do" [bytes q, back s1 s2 k] := by
      have b := back_bytes h (p := q)
      simp only [back] at b ⊢
      simp only [ctor, List.foldr, Rename.term, b, du, un]
    rw [e] at r'
    obtain ⟨n, hn⟩ := turn_ask r'
    exact ⟨n, [], .yield [q], by rw [hn]; rfl, pars_trans (pars_app .refl pv) (live_last cl hV)⟩
  | cons x xs ih =>
    intro t ht hl
    obtain ⟨v, vv, hv, r, pv⟩ := hl.value hc
    obtain ⟨q, k, rfl, hk⟩ := canon_live hc hB hV vv hv
    obtain ⟨r', hr⟩ := down h ht r
    have e : back s1 s2 (ctor doName [bytes q, k]) = ctor "Do" [bytes q, back s1 s2 k] := by
      have b := back_bytes h (p := q)
      simp only [back] at b ⊢
      simp only [ctor, List.foldr, Rename.term, b, du, un]
    rw [e] at r'
    obtain ⟨n, hn⟩ := turn_ask r'
    have hk' : (App Q1 k (bytes x)).refsIn (has (there s1 s2 S)) = true := by
      simp only [ctor, List.foldr, Term.refsIn, refsIn_bytes, Bool.true_and, Bool.and_true] at hr
      simp [Term.refsIn, refsIn_bytes, hr]
    have ha := hk.app (has_input hB cl hV (x := x))
    simp only [Term.inst, Term.sub, sub_bytes, liveType] at ha
    have eb : back s1 s2 (App Q1 k (bytes x)) = App Q1 (back s1 s2 k) (bytes x) := by rw [back_app, back_bytes h]
    cases q with
    | nil =>
      have hy := pd hV «pairVersion.Targets_2f_shared_2f_target_3a_Bytes»
      obtain ⟨o, vo, ho, ro, po⟩ := (ha.at (conv_trans ⟨_, after_nil cl hV, .refl⟩ ⟨_, .step (.delta hy (cl _ _ hy)) .refl, .refl⟩)).value hc
      obtain ⟨o, rfl⟩ := canon_bytes hc.1 hB.types cl vo ho.typed
      obtain ⟨ro', -⟩ := down h hk' ro
      rw [eb, back_bytes h] at ro'
      obtain ⟨n', hn'⟩ := turn_halt ro'
      refine ⟨n, [n'], .halt [[]] o, ?_, pars_trans (pars_app .refl pv) (live_end cl hV po)⟩
      rw [hn]
      simp only [Turns.runOf, hn', Option.map_some, Turns.cons]
    | cons c cs =>
      obtain ⟨n', ns, tr, r1, r2⟩ := ih _ hk' (ha.at ⟨_, after_cons cl hV, .refl⟩)
      rw [eb] at r1
      refine ⟨n, n' :: ns, Turns.cons (c :: cs) tr, ?_, pars_trans (pars_app .refl pv) (live_next cl hV r2)⟩
      rw [hn]
      simp only [Turns.runOf, r1, Option.map_some]

-- the program gives a trace for all inputs, and the main in main.bend's book says its words
theorem told (x : List UInt8) (xs : List (List UInt8)) :
    ∃ ns tr, Turns.traceIn S x xs ns = some tr ∧ Pars B (mainSaid (Form.texts (x :: xs))) (saidOf tr) := by
  have cl := hc.2.1
  have hr := pd hV «pairVersion.Targets_2f_Pair_2f_live_3a_run»
  have ht : (App Q1 (Ref runName) (bytes x)).refsIn (has (there s1 s2 S)) = true := by
    simp only [Term.refsIn, refsIn_bytes, Bool.and_true]
    exact main_in h
  have hl : Has B (App Q1 (Ref runName) (bytes x)) liveType := (Has.ref hr).app (has_input hB cl hV (x := x))
  obtain ⟨n, ns, tr, r1, r2⟩ := told_at hc hB hV h hd xs _ ht hl
  rw [back_app, back_main h, back_bytes h] at r1
  exact ⟨n :: ns, tr, r1, pars_trans (main_cons cl hV) r2⟩

end

-- What the module of the coordinator says
-- ---------------------------------------

-- the module v says what the main says, on all inputs that are a value
def Says (B : Book) (v : List UInt8) : Prop :=
  ∀ g e A, Has B A textsType → ∃ u, Pars B (mainSaid A) u ∧ Pars B (moduleSaid (Form.nat g) (bytes v) (engineOf e) A) u

theorem says_of (hc : Book.Sound B) (hB : Trusted B) (hV : Contains B pairVersion) {s1 s2 : Std.HashMap String String}
    (hs : ∃ d, Book.get B "Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.run__session" = some d ∧
      d.T = «pairVersion.Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.run__session».2)
    (h : In B S runName s1 s2) (hd : other s2 (other s1 "Do") = doName)
    (hw : Runs B (buildOf n (write S)) (bytes v)) : Says B v := by
  intro g e A hA
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  obtain ⟨a, va, ha, -, pa⟩ := hA.value hc
  obtain ⟨as, rfl⟩ := canon_texts wt hB.types cl va (ha.at (csym (texts_conv hB cl hV))).typed
  cases as with
  | nil => exact ⟨list [], pars_trans (pars_app .refl pa) (main_nil cl hV), pars_trans (pars_app .refl pa) (module_nil cl hV)⟩
  | cons x xs =>
    -- the session of v on these inputs has an outcome
    have hr : Has B (sessionRun g v x xs e) outcomeType := by
      obtain ⟨d, hg, hT⟩ := hs
      have f := Has.ref hg
      rw [hT] at f
      exact ((((f.app (has_nat hB.types cl (n := g))).app (has_bytes hB.types cl (p := v))).app (has_bytes hB.types cl (p := x))).app
        (has_texts hB.types cl (rs := xs))).app (has_engine hB cl (e := e))
    obtain ⟨o, vo, ho, ro, po⟩ := hr.value hc
    have pm : Pars B (moduleSaid (Form.nat g) (bytes v) (engineOf e) A)
        (App Q2 (App Q1 (Ref "Targets_2f_Pair_2f_proofs_2f_said_3a_Session.said") o) (Form.texts (x :: xs))) :=
      pars_trans (pars_app .refl pa) (pars_trans (module_cons cl hV) (pars_app (pars_app .refl po) .refl))
    rcases canon_outcome hc hB vo ho with ⟨tr, rfl⟩ | ⟨k, hk, rfl⟩
    · -- a trace of v is the one of the program
      obtain ⟨ns, tr', t', p⟩ := told hc hB hV h hd x xs
      obtain ⟨ns', q⟩ := (hc.wasm_is_right hB hw).1 _ _ _ _ _ ro
      have t := trace_in hB cl hB.base hB.sessions q
      have e : tr = tr' := by
        cases ns <;> cases ns' <;> simp only [Turns.traceIn, reduceCtorEq] at t t'
        exact run_det t t'
      subst e
      exact ⟨saidOf tr, pars_trans (pars_app .refl pa) p, pars_trans pm (session_trace cl hV)⟩
    · exact ⟨mainSaid (Form.texts (x :: xs)), pars_app .refl pa, pars_trans pm (session_failure cl hV hk)⟩

-- The laws, on runs
-- -----------------

-- the coordinator answers at most 4,294,967,295 inputs in this run
abbrev Side.Small (m : Side) (B : Book) (r : Run) : Prop := Runs B (fewOf (r.at m.answered)) (Form.bool true)

-- the module of the coordinator had too little fuel, and the run is not done: it gives nothing
abbrev Side.Short (m : Side) (B : Book) (r : Run) : Prop := Runs B (r.at m.ship) notDone ∧ Runs B (r.at m.stop) notDone

-- the pair w, a, b with the coordinator v is right for the book with the bytes p: it gives no wrong trace; when the book gives a
-- trace, it gives it, or comes to a limit of the ordinary program, in one fuel for all drivers of a size; with enough memory for
-- the ordinary program, and an engine that is open for it, it gives it; and it is never outside of what the models cover. In the
-- second and the third the coordinator can be short of fuel
def Side.Right (m : Side) (B : Book) (v w a b p : List UInt8) : Prop :=
  (∀ f g e i rs d tr, Has B d (Ref m.driver) → m.Small B ⟨f, g, v, e, w, a, b, i, rs, d⟩ →
    Runs B (Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship) (outcomeOf tr) → ∃ ns, Runs B (tracesOf p i rs ns) (Form.some (traceOf tr))) ∧
  (∀ i rs ns tr s, Has B s (Ref m.size) → Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)) →
    ∃ f, ∀ g e d, Has B d (Ref m.driver) → Pars B (App Q1 (Ref m.sizeOf) d) s → m.Small B ⟨f, g, v, e, w, a, b, i, rs, d⟩ →
      m.Short B ⟨f, g, v, e, w, a, b, i, rs, d⟩ ∨
      ∃ r ∈ [outcomeOf tr, outOfMemory, outOfStack, refused], Runs B (Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship) r) ∧
  (∀ i rs ns tr s, Has B s (Ref m.size) → Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)) →
    Pars B (App Q1 (spine (Ref m.isEnough) [(Q2, bytes p), (Q2, bytes i), (Q2, Form.texts rs), (Q2, Form.nats ns)]) s) (Form.bool true) →
    ∃ f, ∀ g e d, Has B d (Ref m.driver) → Pars B (App Q1 (Ref m.sizeOf) d) s → Pars B (App Q1 (Ref m.isOpen) d) (Form.bool true) →
      m.Small B ⟨f, g, v, e, w, a, b, i, rs, d⟩ →
      m.Short B ⟨f, g, v, e, w, a, b, i, rs, d⟩ ∨ Runs B (Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship) (outcomeOf tr)) ∧
  (∀ f g e i rs d, Has B d (Ref m.driver) → m.Small B ⟨f, g, v, e, w, a, b, i, rs, d⟩ →
    ¬ Runs B (Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship) unsupported)

theorem Side.right (m : Side) (hm : m.Holds B) (hc : Book.Sound B) (hB : Trusted B) (hV : Contains B pairVersion) (hv : Says B v)
    (h : Proved B [] (spine (Ref m.ships) [(Q2, bytes w), (Q2, bytes a), (Q2, bytes b), (Q2, bytes p)])) : m.Right B v w a b p := by
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have hT := hB.types
  have hS := hB.sessions
  have hE := hB.exists_
  have hP := hB.base «baseVersion.Pair» (by simp [baseVersion])
  have hi {x} : Has B (bytes x) bytesType := has_input hB cl hV
  have hx {xs} : Has B (Form.texts xs) textsType := has_inputs hB cl hV
  have ht {tr} : Has B (traceOf tr) traceType := plain_trace.has (typed_trace hT cl hS)
  have out {tr} := (outcome_run hS (tr := tr)).pars cl
  -- the inputs that the module answered
  have hA (r : Run) (hd : Has B r.d (Ref m.driver)) : Has B (r.at m.answered) textsType := by
    obtain ⟨d, hg, e⟩ := hm.answered
    have f := Has.ref hg
    rw [e] at f
    exact (((((((((f.app (has_nat hT cl (n := r.f))).app (has_nat hT cl (n := r.g))).app (hi (x := r.v))).app (has_engine hB cl (e := r.e))).app
      (hi (x := r.w))).app (hi (x := r.a))).app (hi (x := r.b))).app (hi (x := r.i))).app (hx (xs := r.rs))).app hd
  -- the laws, with p, b, a and w as variables
  have h : Proved B [bytes p, bytes b, bytes a, bytes w] (spine (Ref m.ships) [(Q2, Var 3), (Q2, Var 2), (Q2, Var 1), (Q2, Var 0)]) :=
    proved_push h (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨plain_bytes.closed, plain_bytes.live⟩)
  obtain ⟨_, g0, e0⟩ := hm.ships
  have h := h.unfold hc g0
  rw [e0] at h
  have ⟨p1, h⟩ := h.pair hc hE hP
  have ⟨p2, h⟩ := h.pair hc hE hP
  have ⟨p3, p4⟩ := h.pair hc hE hP
  obtain ⟨_, g1, e1⟩ := hm.one
  obtain ⟨_, g2, e2⟩ := hm.two
  obtain ⟨_, g3, e3⟩ := hm.three
  obtain ⟨_, g4, e4⟩ := hm.four
  have p1 := p1.unfold hc g1
  rw [e1] at p1
  have p2 := p2.unfold hc g2
  rw [e2] at p2
  have p3 := p3.unfold hc g3
  rw [e3] at p3
  have p4 := p4.unfold hc g4
  rw [e4] at p4
  refine ⟨fun f g e i rs d tr hd few hr => ?_, fun i rs ns tr s hs hg => ?_, fun i rs ns tr s hs hg hf => ?_, fun f g e i rs d hd few hr => ?_⟩
  · obtain ⟨u, s1, s2⟩ := hv g e _ (hA ⟨f, g, v, e, w, a, b, i, rs, d⟩ hd)
    have q := (((((((p1.app (has_nat hT cl (n := f))).app (has_nat hT cl (n := g))).app (hi (x := v))).app (has_engine hB cl (e := e))).app
      (hi (x := i))).app (hx (xs := rs))).app hd).app (ht (tr := tr))
    have q := ((q.app (pars_eq (Runs.pars cl few) .refl)).app (pars_eq s1 s2)).app (pars_eq (hr.pars cl) out)
    obtain ⟨_, vs, hs, q⟩ := (q.sigma hc hE).2
    obtain ⟨ns, rfl⟩ := canon_nats wt hT cl vs hs.typed
    exact ⟨ns, q.gives hc (plain_some plain_trace)⟩
  · have q := ((((p2.app (hi (x := i))).app (hx (xs := rs))).app (has_nats hT cl (ns := ns))).app (ht (tr := tr))).app hs
    obtain ⟨_, vf, hf, q⟩ := ((q.app (pars_eq (hg.pars cl) .refl)).sigma hc hE).2
    obtain ⟨f, rfl⟩ := canon_nat wt hT cl vf hf.typed
    refine ⟨f, fun g e d hd hz few => ?_⟩
    obtain ⟨u, s1, s2⟩ := hv g e _ (hA ⟨f, g, v, e, w, a, b, i, rs, d⟩ hd)
    have q := (((q.app (has_nat hT cl (n := g))).app (hi (x := v))).app (has_engine hB cl (e := e))).app hd
    have q := ((q.app (pars_eq hz .refl)).app (pars_eq (Runs.pars cl few) .refl)).app (pars_eq s1 s2)
    rcases q.either hc hB.either with q | q
    · have ⟨q1, q2⟩ := q.pair hc hE hP
      exact .inl ⟨q1.gives hc plain_end, q2.gives hc plain_end⟩
    · refine .inr ?_
      rcases q.either hc hB.either with q | q
      · exact ⟨_, List.mem_cons_self, (q.eq hc plain_outcome (hX := rfl) (hZ := rfl)).2 (outcome_run hS)⟩
      · -- a run that is_limit holds of gives an outcome of the ordinary program's limits
        have hX := (((((((((p4.app (has_nat hT cl (n := f))).app (has_nat hT cl (n := g))).app (hi (x := v))).app (has_engine hB cl (e := e))).app
          (hi (x := i))).app (hx (xs := rs))).app hd).app (pars_eq (Runs.pars cl few) .refl)).app (pars_eq s1 s2)).asks
            (X := Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship)
        obtain ⟨o, vo, ho, ro, po⟩ := hX.value hc
        have t := (q.gives hc plain_bool (X := wasm.limits (Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship)) (w := Form.bool true)).pars cl
        obtain ⟨u, x, y⟩ := confluent _ _ _ _ t (pars_app .refl po)
        rw [plain_bool.fix x] at y
        exact ⟨o, List.mem_cons_of_mem _ ((wasm_ground hc hB).ends o vo ho y), ro⟩
  · have q := ((((p3.app (hi (x := i))).app (hx (xs := rs))).app (has_nats hT cl (ns := ns))).app (ht (tr := tr))).app hs
    obtain ⟨_, vf, hf', q⟩ := (((q.app (pars_eq (hg.pars cl) .refl)).app (pars_eq hf .refl)).sigma hc hE).2
    obtain ⟨f, rfl⟩ := canon_nat wt hT cl vf hf'.typed
    refine ⟨f, fun g e d hd hz ho few => ?_⟩
    obtain ⟨u, s1, s2⟩ := hv g e _ (hA ⟨f, g, v, e, w, a, b, i, rs, d⟩ hd)
    have q := (((q.app (has_nat hT cl (n := g))).app (hi (x := v))).app (has_engine hB cl (e := e))).app hd
    have q := (((q.app (pars_eq hz .refl)).app (pars_eq ho .refl)).app (pars_eq (Runs.pars cl few) .refl)).app (pars_eq s1 s2)
    rcases q.either hc hB.either with q | q
    · have ⟨q1, q2⟩ := q.pair hc hE hP
      exact .inl ⟨q1.gives hc plain_end, q2.gives hc plain_end⟩
    · exact .inr ((q.eq hc plain_outcome (hX := rfl) (hZ := rfl)).2 (outcome_run hS))
  · obtain ⟨u, s1, s2⟩ := hv g e _ (hA ⟨f, g, v, e, w, a, b, i, rs, d⟩ hd)
    have q := ((((((p4.app (has_nat hT cl (n := f))).app (has_nat hT cl (n := g))).app (hi (x := v))).app (has_engine hB cl (e := e))).app
      (hi (x := i))).app (hx (xs := rs))).app hd
    have q := ((q.app (pars_eq (Runs.pars cl few) .refl)).app (pars_eq s1 s2)).app (pars_eq (hr.pars cl) .refl)
    have hN : Book.get B "Empty" = some «trustedVersion.Empty» := by
      simpa [Rename.defn, Rename.term, «trustedVersion.Empty»] using hB.get (d := «trustedVersion.Empty») (by simp [trustedVersion])
    exact q.empty hc hN

-- for each run there is a fuel of the coordinator, for all its engines with z pages, with which it is not short
def Side.Quiet (m : Side) (B : Book) (v w a b : List UInt8) : Prop :=
  ∀ f i rs d (z : UInt64), Has B d (Ref m.driver) → ∃ g, ∀ e, e.pages = z → ¬ m.Short B ⟨f, g, v, e, w, a, b, i, rs, d⟩

theorem Side.quiet (m : Side) (hm : m.Holds B) (hc : Book.Sound B) (hB : Trusted B) (hV : Contains B pairVersion)
    {s1 s2 : Std.HashMap String String} (h : In B S runName s1 s2) (hd : other s2 (other s1 "Do") = doName)
    (hw : Runs B (buildOf n (write S)) (bytes v)) : m.Quiet B v w a b := by
  intro f i rs d z hd'
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have hT := hB.types
  have hi {x} : Has B (bytes x) bytesType := has_input hB cl hV
  have hx {xs} : Has B (Form.texts xs) textsType := has_inputs hB cl hV
  -- the inputs of the coordinator, and a trace of the program for them
  let H := Run.heard ⟨f, 0, v, ⟨z, [], true, [], []⟩, w, a, b, i, rs, d⟩ m.heard
  have hH : Has B H textsType := by
    obtain ⟨d, hg, e⟩ := hm.heard
    have k := Has.ref hg
    rw [e] at k
    exact ((((((k.app (has_nat hT cl (n := f))).app (hi (x := w))).app (hi (x := a))).app (hi (x := b))).app (hi (x := i))).app (hx (xs := rs))).app hd'
  obtain ⟨l, vl, hl, -, pl⟩ := hH.value hc
  obtain ⟨as, rfl⟩ := canon_texts wt hT cl vl (hl.at (csym (texts_conv hB cl hV))).typed
  have hk := pd hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Book.gives»
  have gives : ∃ ns tr, Pars B (bookGives (bytes (write S)) H (Form.nats ns)) (Form.some (traceOf tr)) := by
    cases as with
    | nil =>
      have p := pars_leaf (xs := [(Q2, bytes (write S)), (Q1, Form.texts []), (Q1, Form.nats [])]) cl hk
      refine ⟨[], .halt [] [], pars_trans (pars_app (pars_app .refl pl) .refl) ?_⟩
      simpa [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Book.gives», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_nil, traceOf, Form.some,
        ctor, Protocol.bytes_nil] using p
    | cons x xs =>
      obtain ⟨ns, tr, t, -⟩ := told hc hB hV h hd x xs
      have p := pars_leaf (xs := [(Q2, bytes (write S)), (Q1, Form.texts (x :: xs)), (Q1, Form.nats ns)]) cl hk
      have e : leaf «pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Book.gives».v [] [(Q2, bytes (write S)), (Q1, Form.texts (x :: xs)), (Q1, Form.nats ns)] =
          tracesOf (write S) x xs ns := by
        simp [«pairVersion.Targets_2f_Pair_2f_proofs_2f_said_3a_Book.gives», leaf, Quan.fld, Term.sub, Env.sub, Term.spine, Turns.texts_cons, tracesOf]
      exact ⟨ns, tr, pars_trans (pars_app (pars_app .refl pl) .refl) (pars_trans (by rw [e] at p; exact p) ((in_trace hc hB t).pars cl))⟩
  obtain ⟨ns, tr, hg⟩ := gives
  obtain ⟨_, ge, ee⟩ := hm.enough
  have q := Proved.law hc ge
  rw [ee] at q
  have q := (((q.app (has_nat hT cl (n := n))).app (hi (x := write S))).app (hi (x := v))).app (pars_eq (hw.pars cl) .refl)
  have q := ((((((q.app (has_nat hT cl (n := f))).app (hi (x := w))).app (hi (x := a))).app (hi (x := b))).app (hi (x := i))).app (hx (xs := rs))).app hd'
  have q := (((q.app (has_bits hT cl (v := z.toNat))).app (has_nats hT cl (ns := ns))).app (plain_trace.has (typed_trace hT cl hB.sessions (tr := tr)))).app
    (pars_eq hg .refl)
  obtain ⟨_, vg, hg', q⟩ := (q.sigma hc hB.exists_).2
  obtain ⟨g, rfl⟩ := canon_nat wt hT cl vg hg'.typed
  refine ⟨g, fun e ez short => ?_⟩
  have pe : Pars B (App Q1 (Ref "Targets_2f_Wasm_2f_spec_3a_Engine.pages") (engineOf e)) (bits 64 z.toNat) := by
    rw [engine_form, ← ez]
    simpa [«sessionVersion.Targets_2f_Wasm_2f_spec_3a_Engine.pages», leaf, ctor, Term.spine, Term.sub, Env.sub] using
      pars_leaf (xs := [(Q1, ctor "Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.Engine" [bits 64 e.pages.toNat, Form.bools e.grows, Form.bool e.accepts, Form.nats e.calls, Form.bools e.bits])])
        cl (hB.sessions «sessionVersion.Targets_2f_Wasm_2f_spec_3a_Engine.pages» (by simp [sessionVersion]))
  have q := ((q.app (has_engine hB cl (e := e))).app (pars_eq pe .refl)).app (pars_eq (Runs.pars cl short.2) .refl)
  have hN : Book.get B "Empty" = some «trustedVersion.Empty» := by
    simpa [Rename.defn, Rename.term, «trustedVersion.Empty»] using hB.get (d := «trustedVersion.Empty») (by simp [trustedVersion])
  exact q.empty hc hN

-- The programs of a pair
-- ----------------------

-- what the program M of src/pair.bend gives for the bytes p is what its main gives in main.bend's book
theorem made_run (hc : Book.Sound B) (hB : Trusted B) (hV : Contains B pairVersion) (h : In B M makerName s1 s2) (hg : Gives M p o n) :
    Runs B (App Q2 (Ref makerName) (bytes p)) (bytes o) := by
  have cl := hc.2.1
  have hk := pd hV «pairVersion.pair_3a_main»
  have hy := pd hV «pairVersion.Targets_2f_shared_2f_target_3a_Bytes»
  obtain ⟨v, s, hv, hu⟩ := hg
  cases unbytes_eq hu
  have r : Runs M (start p) (bytes o) := ⟨n, s, hv⟩
  have hm : Has B (App Q2 (Ref makerName) (bytes p)) bytesType := (Has.ref hk).app (has_input hB cl hV (x := p))
  obtain ⟨u, vu, hu', ru, -⟩ := (hm.at ⟨_, .step (.delta hy (cl _ _ hy)) .refl, .refl⟩).value hc
  obtain ⟨o', rfl⟩ := canon_bytes hc.1 hB.types cl vu hu'.typed
  -- main's one step does not see the quantity at which it is called
  have step (q : Quan) (hq : q = Q1 ∨ q = Q2) : ∃ t, Eval B (App q (Ref makerName) (bytes p)) t ∧
      t = App Q1 (App Q1 (Ref "pair_3a_Book.files") (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.are__few") (bytes p)) (Ref "U32.lit0")))
        (App Q1 (Ref "Book_2f_impl_3a_Book.read") (bytes p)) := by
    refine ⟨_, Eval.walk (xs := [(q, bytes p)]) hk (.cons (fun _ => value_bytes) .nil) ?_, rfl⟩
    rcases hq with rfl | rfl <;>
      simp [«pairVersion.pair_3a_main», walk, bindsAt, Quan.live, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine, Gives.dbytes]
  have r1 : Runs B (App Q1 (Ref makerName) (bytes p)) (bytes o') := by
    obtain ⟨_, e2, rfl⟩ := step Q2 (.inr rfl)
    obtain ⟨_, e1, rfl⟩ := step Q1 (.inl rfl)
    exact .step e1 (.of_steps (.step e2 .refl) ru)
  have ht : (App Q1 (Ref makerName) (bytes p)).refsIn (has (there s1 s2 M)) = true := by
    simp only [Term.refsIn, refsIn_bytes, Bool.and_true]
    exact main_in h
  obtain ⟨r2, -⟩ := down h ht r1
  rw [back_app, back_main h, back_bytes h, back_bytes h] at r2
  obtain rfl := bytes_inj (Kit.runs_det r r2)
  exact ru

end Pair

-- The running pair
-- ----------------

open Pair in
-- a pair is right for a book bk: what Pair.Side.Right says, with the traces of bk's own run in Lean (Turns.lean), and Quiet
def PairRight (B : Book) (m : Side) (v w a b : List UInt8) (bk : Book) : Prop :=
  (∀ f g e i rs d tr, Has B d (Ref m.driver) → m.Small B ⟨f, g, v, e, w, a, b, i, rs, d⟩ →
    Runs B (Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship) (outcomeOf tr) → ∃ ns, Turns.traceIn bk i rs ns = some tr) ∧
  (∀ i rs ns tr s, Has B s (Ref m.size) → Turns.traceIn bk i rs ns = some tr →
    ∃ f, ∀ g e d, Has B d (Ref m.driver) → Pars B (App Q1 (Ref m.sizeOf) d) s → m.Small B ⟨f, g, v, e, w, a, b, i, rs, d⟩ →
      m.Short B ⟨f, g, v, e, w, a, b, i, rs, d⟩ ∨
      ∃ r ∈ [outcomeOf tr, outOfMemory, outOfStack, refused], Runs B (Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship) r) ∧
  (∀ i rs ns tr s, Has B s (Ref m.size) → Turns.traceIn bk i rs ns = some tr →
    Pars B (App Q1 (spine (Ref m.isEnough) [(Q2, bytes (write bk)), (Q2, bytes i), (Q2, Form.texts rs), (Q2, Form.nats ns)]) s) (Form.bool true) →
    ∃ f, ∀ g e d, Has B d (Ref m.driver) → Pars B (App Q1 (Ref m.sizeOf) d) s → Pars B (App Q1 (Ref m.isOpen) d) (Form.bool true) →
      m.Small B ⟨f, g, v, e, w, a, b, i, rs, d⟩ →
      m.Short B ⟨f, g, v, e, w, a, b, i, rs, d⟩ ∨ Runs B (Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship) (outcomeOf tr)) ∧
  (∀ f g e i rs d, Has B d (Ref m.driver) → m.Small B ⟨f, g, v, e, w, a, b, i, rs, d⟩ →
    ¬ Runs B (Run.at ⟨f, g, v, e, w, a, b, i, rs, d⟩ m.ship) unsupported) ∧
  m.Quiet B v w a b

open Pair in
-- the running pair. B is the book of src/main.bend, which --verdict accepts and which holds the laws of the pair; C is the
-- program of src/coordinator.bend, and M the one of src/pair.bend. bin/seed.wasm, wc, writes v for C, u for M and w for a
-- book bk, all three without the defs that never run. u runs on the same bytes of bk, and gives o. Then bk has no pair, and o
-- is empty; or o is main a, the helper b on WASM and the helper c on SPIR-V, each after its size, and both pairs are right
-- for bk (PairRight), for any engine of any of the modules, any order of the lanes and any clocks:
-- 1. No wrong trace: what the pair gives to its host is what bk gives.
-- 2. No other failure: when bk gives a trace, the pair gives it, or comes to a limit of the ordinary module w, in one fuel f
--    of the machines for all drivers of a size; or the coordinator was short of its own fuel g, and the run gave nothing.
-- 3. Enough memory: with the memory that README 3.1 asks for w, and an engine that is open for it, the pair gives the trace,
--    or the coordinator was short.
-- 4. In the subset: the pair never comes to what the models do not cover.
-- 5. For each run there is a fuel g with which the coordinator is not short, for all of its engines of a size.
-- 1 to 4 are about runs in which the coordinator answers at most 4,294,967,295 inputs (Small)
sound theorem trusted_pair {B C M : Book} (hc : Book.check B = .ok ()) (hB : Trusted.missing B = [])
    (hL : ∀ l ∈ pairLaws, l.missing B = []) (hS : Pair.missing B (prune C) (prune M) = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hv : Runs B (wasmRun f1 wc (write (prune C)) e1) (resultOf v))
    (hu : Runs B (wasmRun f2 wc (write (prune M)) e2) (resultOf u))
    (hw : Runs B (wasmRun f3 wc (write (prune bk)) e3) (resultOf w))
    (ho : Runs B (wasmRun f4 u (write (prune bk)) e4) (resultOf o)) :
    o = [] ∨ ∃ a b c : List UInt8, Runs B (filesOf a b c) (bytes o) ∧
      PairRight B wasmSide v w a b (prune bk) ∧ PairRight B spirvSide v w a c (prune bk) := by
  have hB' := Trusted.of_missing hB
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have hT := hB'.types
  have hE := hB'.exists_
  have hP := hB'.base «baseVersion.Pair» (by simp [baseVersion])
  have hV := defs_of hL
  simp only [Pair.missing, List.append_eq_nil_iff] at hS
  obtain ⟨h1, h2, h3⟩ := hS
  have hC := in_of h1
  have hD := Supersolver.Link.need_nil h2
  simp only [beq_iff_eq] at hD
  have hM := in_of h3
  have hi {x} : Has B (bytes x) bytesType := has_input hB' cl hV
  -- the module of the coordinator
  obtain ⟨_, iv⟩ := self_host hc hB hs hv
  obtain ⟨nv, bv⟩ := hc.compiles_build hB' iv
  have says := says_of hc hB' hV (type_of hL (k := «pairVersion.Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.run__session») (by simp [pairLaws])) hC hD bv
  -- the ordinary module
  obtain ⟨_, iw⟩ := self_host hc hB hs hw
  obtain ⟨nw, bw⟩ := hc.compiles_build hB' iw
  -- the programs of the pair
  obtain ⟨_, iu⟩ := self_host hc hB hs hu
  obtain ⟨no, go⟩ := hc.no_wrong_result hB' iu ho
  have ro := made_run hc hB' hV hM go
  -- the law, at the bytes of bk, at w and at o
  have q := (((Law.proved hc (hL pairLaw (by simp [pairLaws]))).app (hi (x := write (prune bk)))).app (has_nat hT cl (n := nw))).app (hi (x := w))
  have q := q.app (pars_eq (bw.pars cl) .refl)
  have q := q.red hc (T' := spine (Ref "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Pairs") [(Q2, Var 3), (Q2, Var 1), (Q2, App Q2 (Ref makerName) (Var 3))]) .refl
  have hp := hV «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Pairs» (by simp [pairVersion])
  have q : Proved B [] (spine (Ref "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Pairs") [(Q2, bytes (write (prune bk))), (Q2, bytes w), (Q2, bytes o)]) :=
    (proved_ground q (T' := spine (Ref "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Pairs") [(Q2, bytes (write (prune bk))), (Q2, bytes w),
      (Q2, App Q2 (Ref makerName) (bytes (write (prune bk))))])).red hc (pars_app .refl (ro.pars cl))
  have q : Proved B [bytes o, bytes w, bytes (write (prune bk))] (spine (Ref "Targets_2f_Pair_2f_proofs_2f_trusted_3a_Pairs") [(Q2, Var 2), (Q2, Var 1), (Q2, Var 0)]) :=
    proved_push q (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨plain_bytes.closed, plain_bytes.live⟩)
  have q := q.unfold hc hp
  rw [show (spine «pairVersion.Targets_2f_Pair_2f_proofs_2f_trusted_3a_Pairs».v [(Q2, Var 2), (Q2, Var 1), (Q2, Var 0)]).betas.betas =
      eitherOf (Lab "Q1") (Lab "Q1") (Eql (Var 0) (ctor "Nil" []) bytesType)
        (sigmaOf (Lab "Q1") (Lab "Q1") bytesType (Lam Q0 (sigmaOf (Lab "Q1") (Lab "Q1") bytesType (Lam Q0 (sigmaOf (Lab "Q1") (Lab "Q1") bytesType (Lam Q0
          (pairOf (Eql (Var 3) (partOf (Var 2) (partOf (Var 1) (partOf (Var 0) (ctor "Nil" [])))) bytesType)
            (pairOf (spine (Ref wasmSide.ships) [(Q2, Var 4), (Q2, Var 2), (Q2, Var 1), (Q2, Var 5)])
              (spine (Ref spirvSide.ships) [(Q2, Var 4), (Q2, Var 2), (Q2, Var 0), (Q2, Var 5)]))))))))) by rfl] at q
  rcases q.either hc hB'.either with q | q
  · -- bk has no pair
    have r := q.gives hc plain_bytes (w := bytes []) (X := bytes o)
    exact .inl (bytes_inj (Kit.runs_det (.refl value_bytes) r))
  · obtain ⟨_, va, ha, q⟩ := (q.sigma hc hE).2
    obtain ⟨_, vb, hb, q⟩ := (q.sigma hc hE).2
    obtain ⟨_, vc, hc', q⟩ := (q.sigma hc hE).2
    have hy := hV «pairVersion.Targets_2f_shared_2f_target_3a_Bytes» (by simp [pairVersion])
    have isBytes {x} (v : Value B x) (h : Has B x bytesType) : ∃ y, x = bytes y :=
      canon_bytes wt hT cl v (h.at ⟨_, .step (.delta hy (cl _ _ hy)) .refl, .refl⟩).typed
    obtain ⟨a, rfl⟩ := isBytes va ha
    obtain ⟨b, rfl⟩ := isBytes vb hb
    obtain ⟨c, rfl⟩ := isBytes vc hc'
    have ⟨qo, q⟩ := q.pair hc hE hP
    have ⟨q1, q2⟩ := q.pair hc hE hP
    -- the traces of bk
    have right {m : Side} {x : List UInt8} (hm : m.Holds B)
        (h : Proved B [] (spine (Ref m.ships) [(Q2, bytes w), (Q2, bytes a), (Q2, bytes x), (Q2, bytes (write (prune bk)))])) :
        PairRight B m v w a x (prune bk) := by
      have ⟨r1, r2, r3, r4⟩ := m.right hm hc hB' hV says h
      refine ⟨fun f g e i rs d tr hd s r => ?_, fun i rs ns tr s hs t => r2 i rs ns tr s hs (in_trace hc hB' t),
        fun i rs ns tr s hs t => r3 i rs ns tr s hs (in_trace hc hB' t), r4, m.quiet hm hc hB' hV hC hD bv⟩
      obtain ⟨ns, t⟩ := r1 f g e i rs d tr hd s r
      exact ⟨ns, trace_in hB' cl hB'.base hB'.sessions t⟩
    refine .inr ⟨a, b, c, ?_, right (wasm_holds hL) (proved_ground q1), right (spirv_holds hL) (proved_ground q2)⟩
    exact (qo.eq hc plain_bytes (X := bytes o) (Z := filesOf a b c)).1 (.refl value_bytes)

open Pair in
-- a program that asks for nothing: what the pair of a book bk gives without requests is the one result of bk itself, with all of
-- its defs
sound theorem pair_result {B : Book} {m : Side} (hc : Book.check B = .ok ()) (hr : PairRight B m v w a b (prune bk)) (hd : Has B d (Ref m.driver))
    (hf : m.Small B ⟨f, g, v, e, w, a, b, i, [], d⟩)
    (h : Runs B (Run.at ⟨f, g, v, e, w, a, b, i, [], d⟩ m.ship) (resultOf o)) : ∃ n, Gives bk i o n := by
  obtain ⟨ns, t⟩ := hr.1 f g e i [] d _ hd hf h
  obtain ⟨n, _, _, r⟩ := Turns.trace_halt.1 t
  exact ⟨n, prune_gives.1 r⟩
