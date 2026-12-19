import Joining.SessionSpec
import Joining.Route

-- Only the source compiler and its checked laws participate in the build.
-- The shipped module is the direct interpreter result for the service Book.
open Quan Term

def replayDef : Def :=
  ⟨"replay", All Q2 listBytes listBytes,
    Lam Q2 (App Q1 (Ref "Compiler_2f_Fast_2f_Session_2f_proof_3a_fresh")
      (App Q1 (Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_read") (Var 0))), false⟩

def routeCheck (B : Book) (key : String) (t : Term) : Bool :=
  match B.get key with
  | none => false
  | some d => d.T == t

def serviceCheck (B : Book) : Bool :=
  routeCheck B "ordinary" (routeType 11 (impl "Compiler.compile") false) &&
  routeCheck B "incremental" (routeType 255 "replay" true) &&
  match B.get "replay" with
  | none => false
  | some d => d.k == replayDef.k && d.T == replayDef.T && d.v == replayDef.v && d.o == replayDef.o

variable {B bk : Book} {wc w i : List UInt8} {fuel k f : Nat} {m : UInt32} {gs : List Bool}

theorem checked_route {key : String} {t : Term} (h : routeCheck B key t = true) :
    ∃ d, B.get key = some d ∧ d.T = t := by
  unfold routeCheck at h
  split at h
  · contradiction
  · exact ⟨_, by assumption, eq_of_beq h⟩

theorem checked_service (h : serviceCheck B = true) :
    (routeCheck B "ordinary" (routeType 11 (impl "Compiler.compile") false) = true ∧
      routeCheck B "incremental" (routeType 255 "replay" true) = true) ∧
      B.get "replay" = some replayDef := by
  simp only [serviceCheck, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have hr := h.2
  cases hg : B.get "replay" with
  | none => simp [hg] at hr
  | some d =>
    simp only [hg, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨⟨⟨hk, ht⟩, hv⟩, ho⟩ := hr
    cases d
    simp only at hk ht hv ho
    rw [hk, ht, hv, ho]

def freshSession (p : List UInt8) : Term :=
  App Q1 (Ref "Compiler_2f_Fast_2f_Session_2f_proof_3a_fresh")
    (App Q1 (Ref "Compiler_2f_Fast_2f_Session_2f_wire_3a_read") (bytes p))

set_option maxRecDepth 20000 in
theorem dispatch_name : impl "dispatch" = "dispatch" := by decide +kernel

theorem through_dispatch (budget : UInt8) (hc : Book.check B = .ok ()) (hB : CompilerProof currentBody B)
    (check : serviceCheck B = true)
    (hs : interp B fuel (writeWithBudget budget bk) = some (w, k)) :
    Runs B (compileOf (writeWithBudget budget bk)) (bytes w) := by
  obtain ⟨⟨hl, _⟩, _⟩ := checked_service check
  obtain ⟨_, hd, ht⟩ := checked_route hl
  have target := hB.get (d := compileDef currentBody) (by simp [compilerDefs])
  have r := hB.enter hs
  simp only [entryCall, currentBody, dispatch_name] at r
  exact route_runs (xs := budget :: bk.defs.reverse.flatMap (Write.defn · ++ Write.tok 12))
    hc hB hd ht target r
