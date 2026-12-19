import Joining.RawSafety
import Joining.RawTotal

open Term Quan

-- 254 is reserved for building this compiler. The payload is the same
-- pruned Book that the ordinary command accepts. No external linker runs.
def selfRequest (B : Book) : List UInt8 := 254 :: write (prune B)

def deploymentCheck (B : Book) : Bool :=
  routeCheck B "install" (All Q2 listBytes listBytes) &&
  routeCheck B "dispatch" (All Q2 listBytes listBytes) &&
  routeCheck B "bootstrap" (routeType 254 "install" true) &&
  routeCheck B "raw__result" rawType &&
  routeCheck B "raw__total" rawTotalType &&
  routeCheck B "raw__memory" rawMemoryType &&
  routeCheck B "raw__safe" rawSafeType

variable {B bk : Book} {wc w i : List UInt8} {fuel k f : Nat} {m : UInt32} {gs : List Bool}

theorem installed_run (hc : Book.check B = .ok ()) (hB : CompilerProof currentBody B)
    (deploy : deploymentCheck B = true)
    (hs : interp B fuel (selfRequest B) = some (wc, k)) :
    Runs B (App Q2 (Ref "install") (bytes (write (prune B)))) (bytes wc) := by
  simp only [deploymentCheck, Bool.and_eq_true] at deploy
  obtain ⟨⟨⟨⟨⟨⟨hi, _⟩, hb⟩, _⟩, _⟩, _⟩, _⟩ := deploy
  obtain ⟨_, target, _⟩ := checked_route hi
  obtain ⟨_, hd, ht⟩ := checked_route hb
  have r := hB.enter hs
  simp only [entryCall, currentBody, dispatch_name, selfRequest] at r
  exact route_runs hc hB hd ht target r

theorem service_compiles (hc : Book.check B = .ok ()) (hb : currentMissing B = [])
    (deploy : deploymentCheck B = true)
    (hs : interp B fuel (selfRequest B) = some (wc, k))
    (hw : Runs B (wasmRun f wc i m gs) (resultOf w)) :
    ∃ n, interp B n i = some (w, n) := by
  have hB := currentChecked hb
  have r := hB.wasm (installed_run hc hB deploy hs) hw
  simp only [deploymentCheck, Bool.and_eq_true] at deploy
  obtain ⟨⟨⟨⟨⟨⟨_, hd⟩, _⟩, law⟩, _⟩, _⟩, _⟩ := deploy
  rcases law_raw_result hc hB law hd r with miss | hit
  · obtain ⟨n, g⟩ := law_no_wrong_result hc hB miss
    exact ⟨n, interp_iff.2 ⟨prune_gives.1 (hB.gives.1 g), Nat.le_refl n⟩⟩
  · have e := hB.main (p := i)
    simp only [entryCall, currentBody, dispatch_name] at e
    obtain ⟨n, st, v⟩ := Runs.step e hit
    exact ⟨n, interp_iff.2 ⟨⟨_, st, v, unbytes_bytes⟩, Nat.le_refl n⟩⟩

theorem service_session (hc : Book.check B = .ok ()) (hb : currentMissing B = [])
    (check : serviceCheck B = true) (deploy : deploymentCheck B = true) (spec : sessionCheck B = true)
    (hs : interp B fuel (selfRequest B) = some (wc, k))
    (hw : Runs B (wasmRun f wc (255 :: i) m gs) (resultOf w)) :
    Contains B sessionVersion ∧ Runs B (freshSession i) (bytes w) := by
  refine ⟨session_checked spec, ?_⟩
  have hB := currentChecked hb
  obtain ⟨_, hi⟩ := service_compiles hc hb deploy hs hw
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
theorem trusted_fueled_service (budget : UInt8) (hc : Book.check B = .ok ()) (hB : currentMissing B = [])
    (check : serviceCheck B = true) (deploy : deploymentCheck B = true)
    (hs : interp B fuel (selfRequest B) = some (wc, k))
    (hw : Runs B (wasmRun f wc (writeWithBudget budget (prune bk)) m gs) (resultOf w)) :
    (∀ f' m' gs' o, Runs B (wasmRun f' w i m' gs') (resultOf o) → ∃ n, Gives bk i o n) ∧
    (∀ o n m', Gives bk i o n → ∃ f', ∀ gs',
      Runs B (wasmRun f' w i m' gs') (resultOf o) ∨ Runs B (wasmRun f' w i m' gs') outOfMemory) ∧
    (∀ o n m', Gives bk i o n → need (prune bk) i n ≤ memory m' →
      ∃ f', Runs B (wasmRun f' w i m' []) (resultOf o)) ∧
    (∀ f' m' gs', ¬ Runs B (wasmRun f' w i m' gs') unsupported) := by
  obtain ⟨n, hn⟩ := service_compiles hc hB deploy hs hw
  have hB := currentChecked hB
  have rc := through_dispatch budget hc hB check hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f' m' gs' o hr
    obtain ⟨n', g⟩ := law_no_wrong_result hc hB (hB.wasm rc hr)
    exact ⟨n', prune_gives.1 ((hB.givesBudget budget).1 g)⟩
  · intro o n' m' g
    obtain ⟨f', r⟩ := law_no_other_failure (m := m') hc hB ((hB.givesBudget budget).2 (prune_gives.2 g))
    exact ⟨f', fun gs' => (r gs').imp (hB.wasm_steps rc) (hB.wasm_steps rc)⟩
  · intro o n' m' g hm
    obtain ⟨f', r⟩ := law_enough_memory hc hB ((hB.givesBudget budget).2 (prune_gives.2 g)) (hB.bigBudget budget hm)
    exact ⟨f', hB.wasm_steps rc r⟩
  · intro f' m' gs' r
    exact law_in_subset hc hB (hB.wasm rc r)

theorem trusted_service (hc : Book.check B = .ok ()) (hB : currentMissing B = [])
    (check : serviceCheck B = true) (deploy : deploymentCheck B = true)
    (hs : interp B fuel (selfRequest B) = some (wc, k))
    (hw : Runs B (wasmRun f wc (write (prune bk)) m gs) (resultOf w)) :
    (∀ f' m' gs' o, Runs B (wasmRun f' w i m' gs') (resultOf o) → ∃ n, Gives bk i o n) ∧
    (∀ o n m', Gives bk i o n → ∃ f', ∀ gs',
      Runs B (wasmRun f' w i m' gs') (resultOf o) ∨ Runs B (wasmRun f' w i m' gs') outOfMemory) ∧
    (∀ o n m', Gives bk i o n → need (prune bk) i n ≤ memory m' →
      ∃ f', Runs B (wasmRun f' w i m' []) (resultOf o)) ∧
    (∀ f' m' gs', ¬ Runs B (wasmRun f' w i m' gs') unsupported) :=
  trusted_fueled_service 0 hc hB check deploy hs hw

-- The service itself retains the compiler's totality, memory and subset
-- guarantees, including for sessions. The fuel is uniform across grows.
theorem service_guarantees (hc : Book.check B = .ok ()) (hb : currentMissing B = [])
    (deploy : deploymentCheck B = true)
    (hs : interp B fuel (selfRequest B) = some (wc, k)) :
    (∀ o n m', Gives B i o n → ∃ f', ∀ gs',
      Runs B (wasmRun f' wc i m' gs') (resultOf o) ∨ Runs B (wasmRun f' wc i m' gs') outOfMemory) ∧
    (∀ o n m', Gives B i o n → need (prune B) i n ≤ memory m' →
      ∃ f', Runs B (wasmRun f' wc i m' []) (resultOf o)) ∧
    (∀ f' m' gs', ¬ Runs B (wasmRun f' wc i m' gs') unsupported) := by
  have hB := currentChecked hb
  have r := installed_run hc hB deploy hs
  simp only [deploymentCheck, Bool.and_eq_true] at deploy
  obtain ⟨⟨⟨⟨⟨⟨hi, _⟩, _⟩, _⟩, ht⟩, hm⟩, hsafe⟩ := deploy
  have dispatch {o n} (g : Gives B i o n) : Runs B (App Q2 (Ref "dispatch") (bytes i)) (bytes o) := by
    have d := hB.enter (interp_iff.2 ⟨g, Nat.le_refl n⟩)
    simpa only [entryCall, currentBody, dispatch_name] using d
  refine ⟨?_, ?_, fun _ _ _ hw => law_raw_safe hc hB hsafe (hB.wasm r hw)⟩
  · intro o n m' g
    obtain ⟨f, all⟩ := law_raw_total (m := m') hc hB ht hi (hB.gives.2 (prune_gives.2 g)) (dispatch g)
    exact ⟨f, fun gs => (all gs).imp (hB.wasm_steps r) (hB.wasm_steps r)⟩
  · intro o n m' g big
    obtain ⟨f, h⟩ := law_raw_memory hc hB hm hi (hB.gives.2 (prune_gives.2 g)) (dispatch g) (hB.big big)
    exact ⟨f, hB.wasm_steps r h⟩
