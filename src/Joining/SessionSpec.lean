import Joining.Generated.Session
import Shared.Code

-- Pin the session specification independently of the optimized index,
-- reduction and journal. The roots are fresh and read. The ordinary
-- compiler and its dependencies are shared with the four compiler laws.
def sessionCheck (B : Book) : Bool :=
  sessionVersion.all fun d =>
    match B.get d.k with
    | none => false
    | some e => e.k == d.k && e.T == d.T && e.v == d.v && e.o == d.o

theorem session_checked (h : sessionCheck B = true) : Contains B sessionVersion := by
  intro d hd
  have he := List.all_eq_true.mp h d hd
  cases hg : B.get d.k with
  | none => simp [hg] at he
  | some e =>
    simp only [hg, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨⟨hk, ht⟩, hv⟩, ho⟩ := he
    cases e
    simp only at hk ht hv ho
    rw [hk, ht, hv, ho]
