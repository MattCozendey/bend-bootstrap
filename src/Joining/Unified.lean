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

private theorem checked_route {key : String} {t : Term} (h : routeCheck B key t = true) :
    ∃ d, B.get key = some d ∧ d.T = t := by
  unfold routeCheck at h
  split at h
  · contradiction
  · exact ⟨_, by assumption, eq_of_beq h⟩

private theorem checked_service (h : serviceCheck B = true) :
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
private theorem dispatch_name : impl "dispatch" = "dispatch" := by decide +kernel

private theorem through_dispatch (hc : Book.check B = .ok ()) (hB : CompilerProof currentBody B)
    (check : serviceCheck B = true)
    (hs : interp B fuel (write bk) = some (w, k)) :
    Runs B (compileOf (write bk)) (bytes w) := by
  obtain ⟨⟨hl, _⟩, _⟩ := checked_service check
  obtain ⟨_, hd, ht⟩ := checked_route hl
  have target := hB.get (d := compileDef currentBody) (by simp [compilerDefs])
  have r := hB.enter hs
  simp only [entryCall, currentBody, dispatch_name] at r
  exact route_runs (xs := (0 : UInt8) :: bk.defs.reverse.flatMap (Write.defn · ++ Write.tok 12))
    hc hB hd ht target r

theorem service_compiles (hc : Book.check B = .ok ()) (hb : currentMissing B = [])
    (check : serviceCheck B = true)
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hw : Runs B (wasmRun f wc i m gs) (resultOf w)) :
    ∃ n, interp B n i = some (w, n) := by
  have hB := currentChecked hb
  obtain ⟨n, g⟩ := CompilerProof.no_wrong_result hc hB (through_dispatch hc hB check hs) hw
  exact ⟨n, interp_iff.2 ⟨prune_gives.1 g, Nat.le_refl n⟩⟩

theorem service_session (hc : Book.check B = .ok ()) (hb : currentMissing B = [])
    (check : serviceCheck B = true) (spec : sessionCheck B = true)
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hw : Runs B (wasmRun f wc (255 :: i) m gs) (resultOf w)) :
    Contains B sessionVersion ∧ Runs B (freshSession i) (bytes w) := by
  refine ⟨session_checked spec, ?_⟩
  have hB := currentChecked hb
  obtain ⟨_, hi⟩ := service_compiles hc hb check hs hw
  have r0 := hB.enter hi
  simp only [entryCall, currentBody, dispatch_name] at r0
  obtain ⟨⟨_, hl⟩, hr⟩ := checked_service check
  obtain ⟨_, hd, ht⟩ := checked_route hl
  have r := route_runs hc hB hd ht hr r0
  have step : Eval B (App Q2 (Ref "replay") (bytes i)) (freshSession i) :=
    Eval.walk (xs := [(Q2, bytes i)]) hr (.cons (fun _ => value_bytes) .nil)
      (by simp [replayDef, walk, bindsAt, Quan.live, takes, Term.sub, Env.sub, Term.spine,
        Gives.dbytes, freshSession])
  exact Runs.of_steps (.step step .refl) r

-- The four original conclusions for modules emitted by the shipped entry.
theorem trusted_service (hc : Book.check B = .ok ()) (hB : currentMissing B = [])
    (check : serviceCheck B = true)
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hw : Runs B (wasmRun f wc (write (prune bk)) m gs) (resultOf w)) :
    (∀ f' m' gs' o, Runs B (wasmRun f' w i m' gs') (resultOf o) → ∃ n, Gives bk i o n) ∧
    (∀ o n m', Gives bk i o n → ∃ f', ∀ gs',
      Runs B (wasmRun f' w i m' gs') (resultOf o) ∨ Runs B (wasmRun f' w i m' gs') outOfMemory) ∧
    (∀ o n m', Gives bk i o n → need (prune bk) i n ≤ memory m' →
      ∃ f', Runs B (wasmRun f' w i m' []) (resultOf o)) ∧
    (∀ f' m' gs', ¬ Runs B (wasmRun f' w i m' gs') unsupported) := by
  obtain ⟨n, hn⟩ := service_compiles hc hB check hs hw
  have hB := currentChecked hB
  have hn := through_dispatch hc hB check hn
  refine ⟨fun f' m' gs' o r => ?_, fun o n' m' g => CompilerProof.no_other_failure hc hB hn (prune_gives.2 g),
    fun o n' m' g hm => CompilerProof.enough_memory hc hB hn (prune_gives.2 g) hm, fun f' m' gs' => CompilerProof.in_subset hc hB hn⟩
  obtain ⟨n', g⟩ := CompilerProof.no_wrong_result hc hB hn r
  exact ⟨n', prune_gives.1 g⟩

-- The service itself retains the compiler's totality, memory and subset
-- guarantees, including for sessions. The fuel is uniform across grows.
theorem service_guarantees (hc : Book.check B = .ok ()) (hb : currentMissing B = [])
    (check : serviceCheck B = true)
    (hs : interp B fuel (write (prune B)) = some (wc, k)) :
    (∀ o n m', Gives B i o n → ∃ f', ∀ gs',
      Runs B (wasmRun f' wc i m' gs') (resultOf o) ∨ Runs B (wasmRun f' wc i m' gs') outOfMemory) ∧
    (∀ o n m', Gives B i o n → need (prune B) i n ≤ memory m' →
      ∃ f', Runs B (wasmRun f' wc i m' []) (resultOf o)) ∧
    (∀ f' m' gs', ¬ Runs B (wasmRun f' wc i m' gs') unsupported) := by
  have hB := currentChecked hb
  have hs := through_dispatch hc hB check hs
  exact ⟨fun _ _ _ g => CompilerProof.no_other_failure hc hB hs (prune_gives.2 g),
    fun _ _ _ g hm => CompilerProof.enough_memory hc hB hs (prune_gives.2 g) hm,
    fun _ _ _ => CompilerProof.in_subset hc hB hs⟩
