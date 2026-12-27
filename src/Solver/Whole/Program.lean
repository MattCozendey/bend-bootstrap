import Solver.Whole.Found
import Solver.Renamed
import Joining.Server
import Joining.SelfHost

-- Program
-- =======
--
-- found_whole: the law of Whole.lean, for the program of src/Solver/Program/main.bend. The model of WASM runs the module as
-- the program (no_wrong_trace), this run is one of the program in Lean (Turns.lean), and so one of its defs in main.bend's
-- book B, where the proofs of Law.Found, Law.Readable and Law.Whole say what a found owes (Found.lean).
-- missingWhole: what this asks of B.

open Quan Term

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Supersolver.Link

-- The names
-- ---------
--
-- The program's own book S, main.bend's book B and the generated files of these proofs give other names to the same defs:
-- `bend -o` puts the path of a file before a name, and it numbers the copies of a def in the order in which it meets them. So
-- the names are found: from the names that are known, both books are walked together (Server.pairs). Nothing here trusts what
-- the walk finds: the defs are compared under the names that it gives.

-- each of the two names of a pair, with the other
def table (ps : List (String × String)) : Std.HashMap String String :=
  ps.foldl (fun m (a, b) => (m.insert a b).insert b a) {}

def other (m : Std.HashMap String String) (s : String) : String := (m[s]?).getD s

-- the names that no renaming here may move: labels of quantities, and those of a list of bytes
def fixed : List String := ["Q0", "Q1", "Q2", "()", "Nil", "Con", "WNil", "WCon", "False", "True"]

-- other m swaps the names of pairs, and leaves those of fixed
def swaps (m : Std.HashMap String String) : Bool :=
  m.toList.all (fun p => m[p.2]? == some p.1) && fixed.all fun k => other m k == k

-- a name can be in both books, for two defs. So a book goes to the other in two steps, and has names of its own between them
def first (ps : List (String × String)) : Std.HashMap String String := table (ps.map fun p => (p.1, p.1 ++ "'"))
def second (ps : List (String × String)) : Std.HashMap String String := table (ps.map fun p => (p.2, p.1 ++ "'"))

-- the names in B of the names of the defs ds, from the pairs of names `known` on
def namesIn (B : Book) (ds : List Def) (known : List (String × String)) : List (String × String) :=
  Server.pairs B (Book.of ds) (2 ^ 40) known {} []

-- What is missing
-- ---------------

-- the defs of ds that B lacks, or holds otherwise. First those whose name the walk found in B (m): a def that is not as it
-- should be stops the walk, so all that only this def names comes after it
def lacks (B : Book) (m : Std.HashMap String String) (ds : List Def) : List String :=
  let same (a b : Def) : Bool := a.k == b.k && a.T == b.T && a.v == b.v && a.o == b.o
  let bad := (ds.filter fun d => match B.get d.k with
    | some c => !same d c
    | none => true).map (·.k)
  bad.filter m.contains ++ bad.filter (!m.contains ·)

def need (b : Bool) (s : String) : List String := if b then [] else [s]

-- the defs that these proofs are about, under their own names
def ours : List Def := theoryVersion ++ (wholeVersion ++ (reader ++ (turnsVersion ++ [«baseVersion.U32.lit4294967295»])))

-- main is i => Solver.start(U32.to_nat(4294967295), i)
def mainBody : Term := Lam Q1 (App Q1 (App Q1 (Ref "main_3a_Solver.start") serverTurns) (Var 0))

-- in main.bend's book: the program's main, and the proofs of the laws, by name
def place (file name : String) : String := "Solver_2f_" ++ file ++ "_3a_" ++ name
def mainName : String := place "Program_2f_main" "main"
def foundName : String := place "Program_2f_proofs_2f_main" "law__found"
def readableName : String := place "Program_2f_proofs_2f_main" "readable"
def wholeName : String := place "Program_2f_proofs_2f_whole" "whole"

-- the types of these proofs, under the names of `ours`
def laws : List (String × Term) :=
  [(foundName, «turnsVersion.law__found».2), (readableName, «turnsVersion.readable».2), (wholeName, «turnsVersion.whole_3a_whole».2)]

-- the names that are known in B, with those of `ours`: what the walk starts from. No law reaches Defs.keep, of which the theory
-- has a copy for src/Solver/Gate.lean, so its name is given
def ourKnown (B : Book) : List (String × String) :=
  let types := laws.foldl (fun r (k, T) => match B.get k with
    | some d => Server.zip T d.T r
    | none => r) [("Defs.keep", "Solver_2f_spec_3a_Defs.keep")]
  match B.get mainName with
  | some d => Server.zip mainBody d.v types
  | none => types

-- what found_whole asks of the book B of src/main.bend, about the book S of src/Solver/Program/main.bend, and that B lacks:
-- the program's defs, as S has them; the theory, the laws, the reader and the reply that the laws speak of; the three proofs,
-- by name and type; and what says that a run of a module is one of its program (traceLaw, compileLaw of
-- src/Joining/Promises.lean). A session asks its host with the constructor Do. The compiler takes this name only without the
-- path of a file, so a program that has its Do in another file never answers, and found_whole says nothing about it: then S
-- has no name Do, the walk finds no pair for it, and "the program's Do" is missing here
def _root_.Supersolver.missingWhole (B S : Book) : List String :=
  let ps := namesIn B S.defs [("main", mainName)]
  let (s1, s2) := (first ps, second ps)
  let qs := namesIn B ours (ourKnown B)
  let (t1, t2) := (first qs, second qs)
  let σ (s : String) := other s2 (other s1 s)
  let τ (s : String) := other t1 (other t2 s)
  let typed (k : String) (T : Term) (f : Def → Term) := match B.get k with
    | some d => need (Rename.term (other t1) (Rename.term (other t2) (f d)) == T) k
    | none => [k]
  need (swaps s1) "names of the program" ++ (need (swaps s2) "names of the program in main.bend's book" ++
  (need (swaps t1) "names of the laws" ++ (need (swaps t2) "names of the laws in main.bend's book" ++
  (need (σ "main" == mainName) "the program's main" ++
  (typed mainName mainBody (·.v) ++
  (laws.flatMap (fun (k, T) => typed k T (·.T)) ++
  (need (τ (σ "Do") == "main_3a_Do") "the program's Do" ++
  (lacks B s2 ((S.defs.map (Rename.defn (other s1))).map (Rename.defn (other s2))) ++
  (lacks B t2 ((ours.map (Rename.defn (other t1))).map (Rename.defn (other t2))) ++
  (traceLaw.missing B ++ compileLaw.missing B))))))))))

-- Facts
-- -----

theorem need_nil (h : need b s = []) : b = true := by
  unfold need at h; split at h <;> simp_all

theorem swaps_fixed (h : swaps m = true) : ∀ s ∈ fixed, other m s = s := by
  simp only [swaps, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2

theorem swaps_ok (h : swaps m = true) : Rename.Ok (other m) where
  inv s := by
    have h' := h
    simp only [swaps, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h'
    cases e : m[s]? with
    | none => simp [other, e]
    | some t =>
      have := h'.1 (s, t) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 e)
      simp only at this
      simp [other, e, this]
  qs s hs := swaps_fixed h s (by simp [QS] at hs; rcases hs with rfl | rfl | rfl <;> simp [fixed])

theorem lacks_nil (h : lacks B m ds = []) : Contains B ds := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
  have h : ∀ k, k ∉ _ := fun k hk => by
    cases e : m.contains k
    · exact List.filter_eq_nil_iff.1 h2 k hk (by simp [e])
    · exact List.filter_eq_nil_iff.1 h1 k hk e
  have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 (List.eq_nil_iff_forall_not_mem.2 h)) d hd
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

-- A session under other names
-- ---------------------------

open Server (Talk)

theorem talk_term (h : Rename.Ok σ) (hf : ∀ s ∈ fixed, σ s = s)
    (hs : ∀ k d, Book.get (Rename.book σ S) k = some d → Book.get B k = some d) (k : Talk S go t cs rs) :
    Talk B (σ go) (Rename.term σ t) cs rs := by
  have u : σ "()" = "()" := hf _ (by simp [fixed])
  have up {t v} (r : Runs S t v) : Runs B (Rename.term σ t) (Rename.term σ v) :=
    have ⟨n, s, hv⟩ := Rename.runs_term h r
    ⟨n, s.sub hs, hv.sub hs⟩
  induction k with
  | last r => exact .last (by simpa [ctor, Rename.term, u, term_bytes hf] using up r)
  | next r _ ih => exact .next (by simpa [ctor, Rename.term, u, term_bytes hf] using up r) (by simpa [Rename.term, term_bytes hf] using ih)

theorem talk_eval (e : Eval B t u) (k : Talk B go t cs rs) : Talk B go u cs rs := by
  have down {v} (r : Runs B t v) : Runs B u v := by
    obtain ⟨n, s, hv⟩ := r
    cases s with
    | refl => exact (eval_value e hv).elim
    | step e' s => rw [eval_det e e']; exact ⟨_, s, hv⟩
  cases k with
  | last r => exact .last (down r)
  | next r k => exact .next (down r) k

-- What the program's reply is
-- ---------------------------

section
variable {C : Book} (cl : Book.Closed C) (hT : Contains C turnsVersion)
include cl hT

local macro "tv" d:term : term => `(hT $d (by simp [turnsVersion]))

theorem live_said (k : Talk C "main_3a_Do" t cs rs) (hr : rs[0]? = some r) : Pars C (App Q1 (Ref "turns_3a_Live.said") t) (bytes r) := by
  have go {k} (h : Runs C t (ctor "main_3a_Do" [bytes r, k])) : Pars C (App Q1 (Ref "turns_3a_Live.said") t) (bytes r) :=
    pars_trans (pars_app .refl (h.pars cl)) (pars_call (xs := [(Q1, _)]) cl (tv «turnsVersion.turns_3a_Live.said») (by simp only [«turnsVersion.turns_3a_Live.said»]; walks))
  cases k with
  | last h => simp at hr; subst hr; exact go h
  | next h _ => simp at hr; subst hr; exact go h

-- Live.reply(before, t, a)
def nextOf (before : List (List UInt8)) (t : Term) (a : List UInt8) : Term :=
  App Q1 (App Q1 (App Q1 (Ref "turns_3a_Live.reply") (Form.texts before)) t) (bytes a)

theorem live_reply (k : Talk C "main_3a_Do" t (before ++ a :: after) rs) (hr : rs[before.length + 1]? = some r) : Pars C (nextOf before t a) (bytes r) := by
  have hk := tv «turnsVersion.turns_3a_Live.reply»
  induction before generalizing t rs with
  | nil =>
    cases k with
    | @next _ s k _ _ _ h l =>
      refine pars_trans (pars_app (pars_app .refl (h.pars cl)) .refl) (pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk
        (u := App Q1 (Ref "turns_3a_Live.said") (App Q1 k (bytes a))) (by simp only [«turnsVersion.turns_3a_Live.reply»]; walks)) (live_said cl hT l (by simpa using hr)))
  | cons q before ih =>
    cases k with
    | @next _ s k _ _ _ h l =>
      refine pars_trans (pars_app (pars_app .refl (h.pars cl)) .refl) (pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk
        (u := nextOf before (App Q1 k (bytes q)) a) (by simp only [«turnsVersion.turns_3a_Live.reply», nextOf]; walks)) (ih l (by simpa using hr)))

-- the session of at most N commands, whose first one is q
def startOf (N : Term) (q : List UInt8) : Term := App Q1 (App Q1 (Ref "main_3a_Solver.start") N) (bytes q)

-- reply(N, before, a) is the reply to a, after the commands before, in the session that begins with the first of them
theorem reply_pars (hN : Term.Closed N) (k : Talk C "main_3a_Do" (startOf N q) more rs) (e : q :: more = before ++ a :: after)
    (hr : rs[before.length]? = some r) : Pars C (App Q1 (App Q1 (App Q1 (Ref "reply") N) (Form.texts before)) (bytes a)) (bytes r) := by
  let begin : Term := Lam Q1 (App Q1 (App Q1 (Ref "main_3a_Solver.start") N) (Var 0))
  have b {i} : Pars C (App Q1 begin (bytes i)) (startOf N i) := by
    refine .step (.beta par_refl par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, startOf, hN _]; exact .refl
  have hs := tv «turnsVersion.turns_3a_Session.reply»
  have h0 : Pars C (App Q1 (App Q1 (App Q1 (Ref "reply") N) (Form.texts before)) (bytes a))
      (App Q1 (App Q1 (App Q1 (Ref "turns_3a_Session.reply") (Form.texts before)) (bytes a)) begin) := by
    have hp := tv «turnsVersion.reply»
    refine .step (.app (.app (.app (.delta hp (cl _ _ hp)) par_refl) par_refl) par_refl) ?_
    refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub]
    refine .step (.app (.beta par_refl par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub]
    refine .step (.beta par_refl par_refl) ?_
    have ht : Term.Closed (Form.texts before) := (plain_texts (rs := before)).closed
    simp only [Term.inst, Term.sub, Subst.up, Subst.one, Term.ren, closed_ren ht, closed_ren hN, ht _, hN _]; exact .refl
  refine pars_trans h0 ?_
  cases before with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hs (u := App Q1 (Ref "turns_3a_Live.said") (App Q1 begin (bytes q)))
      (by simp only [«turnsVersion.turns_3a_Session.reply»]; walks)) (pars_trans (pars_app .refl b) (live_said cl hT k (by simpa using hr)))
  | cons p before =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hs (u := nextOf before (App Q1 begin (bytes q)) a)
      (by simp only [«turnsVersion.turns_3a_Session.reply», nextOf]; walks)) (pars_trans (pars_app (pars_app .refl b) .refl) (live_reply cl hT k (by simpa using hr)))
end

-- The law
-- -------

theorem typed_nil {B : Book} {g : Def → Term} (h : (match B.get k with | some d => need (g d == T) k | none => [k]) = []) :
    ∃ d, Book.get B k = some d ∧ g d = T := by
  revert h; split
  · rename_i d e; intro h; exact ⟨d, e, by simpa using need_nil h⟩
  · intro h; cases h

-- main.bend's book under the names of `ours`: it has the theory, the laws and their proofs, and a run of the module w is there
-- what the def reply gives
theorem linked {B S : Book} {w : List UInt8} (hc : Book.Sound B) (hB : Trusted.missing B = []) (hm : missingWhole B (prune S) = [])
    (hw : Compiled B S w) :
    ∃ C, Sound.Whole C ∧ Contains C reader ∧ Sound.Replies B C w ∧ ∃ found readable whole, Sound.Laws C found readable whole := by
  simp only [missingWhole, List.append_eq_nil_iff] at hm
  generalize hps : namesIn B (prune S).defs [("main", mainName)] = ps at hm
  generalize hqs : namesIn B ours (ourKnown B) = qs at hm
  obtain ⟨m1, m2, m3, m4, m7, m9, m10, m8, m5, m6, m11, m12⟩ := hm
  have m1 := need_nil m1
  have m2 := need_nil m2
  have m3 := need_nil m3
  have m4 := need_nil m4
  have m7 := need_nil m7
  have m8 := need_nil m8
  simp only [beq_iff_eq] at m7 m8
  let C1 := Rename.book (other (second qs)) B
  let C := Rename.book (other (first qs)) C1
  have cl := hc.2.1
  -- the laws in C
  have hours : Contains C ours := Rename.contains_book (swaps_ok m3) (Rename.contains_book (swaps_ok m4) (lacks_nil m6))
  have wt : Book.WellTyped C := Rename.typed_book (swaps_ok m3) (Rename.typed_book (swaps_ok m4) hc.1)
  have lv : Book.Live C := Rename.live_book (swaps_ok m3) (Rename.live_book (swaps_ok m4) hc.2)
  haveI : Sound.Whole C := { wt, lv, has := fun d hd => hours d (by simp [ours, hd]), whole := fun d hd => hours d (by simp [ours, hd]) }
  have get {k d} (h : Book.get B k = some d) : Book.get C (other (first qs) (other (second qs) k)) =
      some (Rename.defn (other (first qs)) (Rename.defn (other (second qs)) d)) := by
    simp only [C, C1]; rw [Rename.get_book (swaps_ok m3), (swaps_ok m3).inv, Rename.get_book (swaps_ok m4), (swaps_ok m4).inv, h]; rfl
  have law {k T} (hk : (k, T) ∈ laws) : ∃ d, Book.get C (other (first qs) (other (second qs) k)) = some d ∧ d.T = T := by
    obtain ⟨d, hd, e⟩ := typed_nil (List.flatMap_eq_nil_iff.1 m10 _ hk)
    exact ⟨_, get hd, e⟩
  have hL : Sound.Laws C _ _ _ := ⟨law (k := foundName) (by simp [laws]), law (k := readableName) (by simp [laws]), law (k := wholeName) (by simp [laws])⟩
  refine ⟨C, ‹_›, fun d hd => hours d (by simp [ours, hd]), ?_, _, _, _, hL⟩
  -- a run of the module is one of the program
  rintro before after rs page r ⟨f, e, q, more, eq, run⟩ hr
  have hB' := Trusted.of_missing hB
  obtain ⟨fuel, wc, k, f', e', hi, hw⟩ := hw
  obtain ⟨_, hi⟩ := self_host hc hB hi hw
  obtain ⟨n, hn⟩ := hc.compiles_build hB' m12 hi
  obtain ⟨ns, t⟩ := hc.no_wrong_trace hB' m11 hn run
  have hb : Contains B baseVersion := fun d m => Law.holds m11 d (by simp [traceLaw, m])
  have hE : Contains B sessionVersion := fun d m => Law.holds m11 d (by simp [traceLaw, m])
  have talk := Server.talk_of_trace (trace_in hB' cl hb hE t)
  -- and of its defs in B, and in C
  have talk := talk_term (B := Rename.book (other (first ps)) (prune S)) (swaps_ok m1) (swaps_fixed m1) (fun _ _ h => h) talk
  have talk := talk_term (B := B) (swaps_ok m2) (swaps_fixed m2) (get_contains (lacks_nil m5)) talk
  have talk := talk_term (B := C1) (swaps_ok m4) (swaps_fixed m4) (fun _ _ h => h) talk
  have talk := talk_term (B := C) (swaps_ok m3) (swaps_fixed m3) (fun _ _ h => h) talk
  rw [m8] at talk
  simp only [start, Rename.term, term_bytes (swaps_fixed m1), term_bytes (swaps_fixed m2), term_bytes (swaps_fixed m3), term_bytes (swaps_fixed m4), m7] at talk
  -- main is a call of Solver.start
  obtain ⟨d, hd, hv⟩ := typed_nil m9
  have talk : Talk C "main_3a_Do" (startOf serverTurns q) more rs := talk_eval (Eval.walk (xs := [(Q1, bytes q)]) (u := startOf serverTurns q)
    (get hd) (.cons (fun _ => value_bytes) .nil)
    (by simp only [Rename.defn]; rw [hv]; simp [mainBody, startOf, serverTurns, walk, bindsAt, Quan.live, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine])) talk
  have hN : Has C serverTurns (Ref "Nat") := by
    have a := Has.ref (hours «theoryVersion.U32.to__nat» (by simp [ours, theoryVersion]))
    have b := Has.ref (hours «baseVersion.U32.lit4294967295» (by simp [ours]))
    exact ⟨fun _ => rfl, live_app.2 ⟨a.live, fun _ => b.live⟩, .app a.typed b.typed⟩
  have p := reply_pars lv.1 (fun d hd => hours d (by simp [ours, hd])) hN.closed talk eq.symm hr
  obtain ⟨v, hv, ev⟩ := Sound.val_mk hN
  obtain ⟨n, rfl⟩ := (Sound.val_nat (l := [])).1 hv
  refine ⟨n, ?_⟩
  rw [← ev]
  exact Sound.mk_eq.2 ⟨_, p, .refl⟩

theorem _root_.Supersolver.found_whole : found_whole_statement missingWhole := by
  intro B S w hc hB hm hw bk holes bodies hf
  obtain ⟨C, _, hr, hR, _, _, _, hL⟩ := linked hc hB hm hw
  exact Sound.found_whole_of hL hr hR hf

-- One def. When a found names the def k, then k is well typed and live in the filled book, as Book.WellTyped and Book.Live
-- ask of it. The defs that it names need a found of their own
def _root_.Supersolver.found_one_statement (missing : Book → Book → List String) : Prop :=
  ∀ (B S : Book) (w : List UInt8), Book.Sound B → Trusted.missing B = [] → missing B (prune S) = [] → Compiled B S w →
    ∀ (bk : Book) (holes : List String) (bodies : List Term) (k : String), FoundIn B w bk holes bodies k →
      DefRight (fill bk holes bodies) k

theorem _root_.Supersolver.found_one : found_one_statement missingWhole := by
  intro B S w hc hB hm hw bk holes bodies k hf
  obtain ⟨C, _, hr, hR, _, _, _, hL⟩ := linked hc hB hm hw
  exact Sound.found_one_of hL hr hR hf

end Supersolver.Link
