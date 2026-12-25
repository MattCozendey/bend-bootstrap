import Solver.Claim
import Solver.Generated.Places

-- Verdict
-- =======
--
-- missing B S: what found_def and found_book (Laws.lean) ask of the book B of src/main.bend, about the
-- solver's own book S (pruned), and that B lacks. And the two laws, for this missing and the proposed protocol
-- (Protocol.lean): each says nothing until missing is [] on the real books, which a run shows (scripts/Missing.lean).
--
-- B asks for three things under the names of main.bend's book: the solver's defs, as S has them; the theory's
-- and the reader's defs, that the law's type uses; and a proof of that law about the solver's main.
--
-- The solver is src/Solver/Core/main.bend, whose book S names each file from src/Solver/Core, and main.bend's
-- book names it from src. Its file has one def, main, so that each other name with no file is Base's.

open Quan Term

set_option linter.unusedSimpArgs false

namespace Supersolver

-- Renamings
-- ---------

-- the renaming that swaps s and f s, for each s that dom has and f s that it has not, where g takes f back
def swap (dom : String → Bool) (f g : String → String) (s : String) : String :=
  let moved (s : String) : Bool := dom s && !dom (f s) && g (f s) == s
  if moved s then f s else if moved (g s) && f (g s) == s then g s else s

theorem swap_swap : swap dom f g (swap dom f g s) = s := by
  by_cases h : (dom s && !dom (f s) && g (f s) == s) = true
  · have e : swap dom f g s = f s := by simp only [swap, h, ite_true]
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rw [e]; simp [swap, h]
  · by_cases h2 : ((dom (g s) && !dom (f (g s)) && g (f (g s)) == g s) && f (g s) == s) = true
    · have e : swap dom f g s = g s := by simp only [swap, h, h2, ite_true, Bool.false_eq_true, ite_false]
      rw [e]
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
      obtain ⟨⟨⟨h3, h4⟩, -⟩, h5⟩ := h2
      rw [h5] at h4
      simp [swap, h3, h4, h5]
    · have e : swap dom f g s = s := by simp only [swap, h, h2, Bool.false_eq_true, ite_false]
      rw [e, e]

-- s without the prefix p
def cut (p s : String) : Option String :=
  if p.toList.isPrefixOf s.toList then some (String.ofList (s.toList.drop p.length)) else none

def hasFile (s : String) : Bool := (s.splitOn "_3a_").length > 1

-- the name in main.bend's book of a name of the solver's book, and back
def solverMain : String := "Solver_2f_Core_2f_main_3a_main"
def fromSolver (s : String) : String :=
  if s == "main" then solverMain else match cut "_2e_._2f_.._2f_" s with
    | some t => t
    | none => match cut "_2e_._2f_" s with
      | some t => "Solver_2f_" ++ t
      | none => if hasFile s then "Solver_2f_Core_2f_" ++ s else s
def toSolver (s : String) : String :=
  if s == solverMain then "main" else match cut "Solver_2f_Core_2f_" s with
    | some t => t
    | none => match cut "Solver_2f_" s with
      | some t => "_2e_._2f_" ++ t
      | none => if hasFile s then "_2e_._2f_.._2f_" ++ s else s

-- the same for a name of theoryVersion or of the reader
def fromTheory (s : String) : String :=
  match theoryPlaces.find? (·.2.contains s) with
  | some (p, _) => p ++ s
  | none => s
def toTheory (s : String) : String := (theoryPlaces.findSome? fun p => cut p.1 s).getD s

def theorySwap : String → String := swap (fun s => theoryPlaces.any (·.2.contains s)) fromTheory toTheory
def solverSwap (names : Std.HashSet String) : String → String := swap names.contains fromSolver toSolver

def namesOf (S : Book) : Std.HashSet String := Std.HashSet.ofList (Sound.defsNames S.defs)

-- What is missing
-- ---------------

-- the names that no renaming may move: the labels of quantities, and those of a list of bytes
def fixed : List String := ["Q0", "Q1", "Q2", "()", "Nil", "Con", "WNil", "WCon", "False", "True"]

def moves (σ : String → String) : List String := (fixed.filter fun k => σ k != k).map ("a renaming moves " ++ ·)

-- the defs of ds that B lacks, or holds otherwise
def lacks (B : Book) (ds : List Def) : List String :=
  let same (a b : Def) : Bool := a.k == b.k && a.T == b.T && a.v == b.v && a.o == b.o
  (ds.filter fun d => match B.get d.k with
    | some c => !same d c
    | none => true).map (·.k)

-- the law, by name and type: the proof in src/Solver/Core/proofs/main.bend, of Law.Run(main)
def lawName : String := "Solver_2f_Core_2f_proofs_2f_main_3a_run__is__right"
def lawType : Term := App Q1 (Ref (theorySwap "Law.Run")) (Lam Q2 (App Q2 (Ref solverMain) (Var 0)))

-- of the theory, of the reader and of the law
def missingLaw (B : Book) : List String :=
  moves theorySwap ++ (lacks B ((theoryVersion ++ reader).map (Rename.defn theorySwap)) ++
  (match B.get lawName with
    | some d => if d.T == lawType then [] else [lawName ++ ", of the type of Law.Run"]
    | none => [lawName]))

-- of the solver's book S
def missingSolver (B S : Book) : List String :=
  let names := namesOf S
  moves (solverSwap names) ++ (lacks B (S.defs.map (Rename.defn (solverSwap names))) ++
  ((match S.get "main" with
    | some ⟨_, _, Lam Q2 _, _⟩ => []
    | _ => ["main(+i) of the solver's book"]) ++
  (if solverSwap names "main" == solverMain then [] else ["the solver's main is not at " ++ solverMain])))

def missing (B S : Book) : List String := missingSolver B S ++ missingLaw B

-- Facts
-- -----

theorem moves_nil (h : moves σ = []) : ∀ s ∈ fixed, σ s = s := by
  intro s hs
  have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h) s hs
  simpa using this

theorem swap_ok (h : moves (swap dom f g) = []) : Rename.Ok (swap dom f g) :=
  ⟨fun _ => swap_swap, fun s hs => moves_nil h s (by simp [QS] at hs; rcases hs with rfl | rfl | rfl <;> simp [fixed])⟩

theorem lacks_nil (h : lacks B ds = []) : Contains B ds := by
  intro d hd
  have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h) d hd
  revert this
  cases hg : Book.get B d.k with
  | none => simp
  | some c =>
    obtain ⟨k, T, v, o⟩ := d
    obtain ⟨k', T', v', o'⟩ := c
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Option.some.injEq]
    rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    rfl

section
variable {σ : String → String} (h : ∀ s ∈ fixed, σ s = s)
include h

theorem term_bool : Rename.term σ (Form.bool b) = Form.bool b := by
  cases b <;> simp [Form.bool, ctor, Rename.term, h _ (show "()" ∈ fixed by simp [fixed]),
    h _ (show "True" ∈ fixed by simp [fixed]), h _ (show "False" ∈ fixed by simp [fixed])]

theorem term_bits : Rename.term σ (bits n v) = bits n v := by
  induction n generalizing v with
  | zero => simp [bits, ctor, Rename.term, h _ (show "()" ∈ fixed by simp [fixed]), h _ (show "WNil" ∈ fixed by simp [fixed])]
  | succ n ih =>
    simp only [bits, ctor, List.foldr, Rename.term, ih, h _ (show "()" ∈ fixed by simp [fixed]), h _ (show "WCon" ∈ fixed by simp [fixed])]
    split <;> simp [Rename.term, h _ (show "()" ∈ fixed by simp [fixed]),
      h _ (show "True" ∈ fixed by simp [fixed]), h _ (show "False" ∈ fixed by simp [fixed])]

theorem term_bytes : Rename.term σ (bytes bs) = bytes bs := by
  induction bs with
  | nil => simp [bytes, list, ctor, Rename.term, h _ (show "()" ∈ fixed by simp [fixed]), h _ (show "Nil" ∈ fixed by simp [fixed])]
  | cons b bs ih =>
    have ih : Rename.term σ (list (bs.map byte)) = list (bs.map byte) := ih
    simp only [bytes, List.map_cons, list, ctor, List.foldr, Rename.term, ih, byte, term_bits h,
      h _ (show "()" ∈ fixed by simp [fixed]), h _ (show "Con" ∈ fixed by simp [fixed])]
end

theorem get_contains {ds : List Def} (h : Contains B ds) : ∀ k d, Book.get (Book.of ds) k = some d → Book.get B k = some d := by
  intro k d e
  rw [get_find] at e
  have m := List.mem_of_find?_eq_some e
  have := List.find?_some e
  simp only [beq_iff_eq] at this
  exact this ▸ h d m

-- a run of the solver's main in its own book is one of its def in a book that has its defs, renamed
theorem gives_runs (h : Rename.Ok σ) (hf : ∀ s ∈ fixed, σ s = s) (hS : Contains B (S.defs.map (Rename.defn σ)))
    (g : _root_.Gives S i o k) : Runs B (App Q1 (Ref (σ "main")) (bytes i)) (bytes o) := by
  obtain ⟨v, s, hv, hu⟩ := g
  cases unbytes_eq hu
  have s := Rename.steps_term h s
  have hv := Rename.value_term h hv
  simp only [start, Rename.term, term_bytes hf] at s hv
  exact ⟨_, Steps.sub (get_contains hS) s, Value.sub (get_contains hS) hv⟩

-- the same call at the quantity of the def's binder
theorem runs_q2 (cl : Book.Closed B) (hk : Book.get B m = some d) (hd : d.v = Lam Q2 f) (r : Runs B (App Q1 (Ref m) (bytes i)) (bytes o)) :
    Pars B (App Q2 (Ref m) (bytes i)) (bytes o) := by
  have p q : Pars B (App q (Ref m) (bytes i)) (inst f (bytes i)) := by
    have := Par.delta (bk := B) hk (cl _ _ hk)
    rw [hd] at this
    exact .step (.app this par_refl) (.step (.beta par_refl par_refl) .refl)
  obtain ⟨c, a, b⟩ := confluent B _ _ _ (p Q1) (r.pars cl)
  cases plain_bytes.fix b
  exact pars_trans (p Q2) a

-- The laws
-- --------

theorem shown (wt : Book.WellTyped B) (lv : Book.Live B) (h : missing B S = [])
    (g : _root_.Gives S (protocol.ask bk holes goals) (protocol.found bodies) k) :
    (goals = [] → Shown (Sound.bookT (fill bk holes bodies).defs)) ∧ ∀ g ∈ goals, Shown (Solver.provenOf (fill bk holes bodies).defs g) := by
  simp only [missing, missingSolver, missingLaw, List.append_eq_nil_iff] at h
  obtain ⟨⟨h2, h3, h5, h6⟩, h1, h4, h7⟩ := h
  have k1 : Rename.Ok theorySwap := swap_ok h1
  have k2 : Rename.Ok (solverSwap (namesOf S)) := swap_ok h2
  have h3 := lacks_nil h3
  have h4 := lacks_nil h4
  have h6 : solverSwap (namesOf S) "main" = solverMain := by
    revert h6; split
    · rename_i e; intro _; simpa using e
    · intro h; cases h
  -- the solver's main in B
  obtain ⟨f, hm⟩ : ∃ d f, Book.get B solverMain = some d ∧ d.v = Lam Q2 f := by
    revert h5; split
    · rename_i k T f o e
      intro _
      rw [get_find] at e
      have m := List.mem_of_find?_eq_some e
      have := List.find?_some e
      simp only [beq_iff_eq] at this
      subst this
      have := h3 _ (List.mem_map_of_mem m)
      simp only [Rename.defn, Rename.term, h6] at this
      exact ⟨_, _, this, rfl⟩
    · intro h; cases h
  have r := gives_runs k2 (moves_nil h2) h3 g
  rw [h6] at r
  obtain ⟨f, hm, hv⟩ := hm
  have r := runs_q2 lv.1 hm hv r
  -- the law in B
  obtain ⟨d, hl, hT⟩ : ∃ d, Book.get B lawName = some d ∧ d.T = lawType := by
    revert h7; split
    · rename_i d e; intro h; refine ⟨d, e, ?_⟩; revert h; split
      · rename_i e; intro _; simpa using e
      · intro h; cases h
    · intro h; cases h
  -- and in B, renamed
  let C := Rename.book theorySwap B
  have hc := Rename.contains_book k1 h4
  have hC : Sound.Code C := ⟨Rename.typed_book k1 wt, Rename.live_book k1 lv, fun d hd => hc d (List.mem_append_left _ hd)⟩
  have hl' : Book.get C (theorySwap lawName) = some (Rename.defn theorySwap d) := by
    simp only [C]; rw [Rename.get_book k1, k1.inv, hl]; rfl
  have hT' : (Rename.defn theorySwap d).T = Sound.lawT (theorySwap solverMain) := by
    simp only [Rename.defn, hT, lawType, Rename.term, k1.inv, Sound.lawT]
  have r' : Pars C (App Q2 (Ref (theorySwap solverMain)) (bytes (protocol.ask bk holes goals))) (bytes (protocol.found bodies)) := by
    have := Rename.pars_term k1 r
    simpa only [Rename.term, term_bytes (moves_nil h1)] using this
  have := Sound.claim_sound (fun d hd => hc d (List.mem_append_right _ hd)) hl' hT' r'
  exact ⟨fun e => have ⟨v, h⟩ := this.1 e; ⟨C, v, hC, h⟩, fun g hg => have ⟨v, h⟩ := this.2 g hg; ⟨C, v, hC, h⟩⟩

theorem found_book_sound : found_book_sound_statement protocol missing :=
  found_book_of fun _ _ ⟨wt, lv⟩ h _ _ _ _ g => (shown wt lv h g).1 rfl

theorem found_def_sound : found_def_sound_statement protocol missing :=
  found_def_of fun _ _ ⟨wt, lv⟩ h _ _ _ _ _ g => (shown wt lv h g).2

theorem found_book : found_book_statement protocol missing :=
  fun B S w hc => found_book_sound B S w (.of_check hc)

theorem found_def : found_def_statement protocol missing :=
  fun B S w hc => found_def_sound B S w (.of_check hc)

end Supersolver
