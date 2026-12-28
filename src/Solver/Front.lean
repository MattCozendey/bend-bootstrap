import Solver.Gate
import Joining.SelfHost

-- Front
-- =====
--
-- trusted_front: the law of Gate.lean for the front end that runs, bin/front.wasm. That law is about any front end, so on
-- its own it says nothing of what the program of src/front.bend does with its own. Here the program's defs are those of
-- main.bend's book (Front.missing), a run of the module is one of the program (no_wrong_result), and its main gives the
-- parser of that book to the gate.

open Quan Term

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Front

open Supersolver.Link

-- the program's main, and the parser, in main.bend's book
def mainName : String := "front_3a_main"
def writeName : String := "front_3a_Front.write"

-- the parser of src/front.bend on the command 'M'
def parser : Term := App Q1 (Ref writeName) (byte 77)

-- the body of main, in main.bend's book: Nil{} => Gate.main(files => refused{files}, Nil{}),
-- Con{c, files} => Gate.main(files => Front.write(c, files), Con{c, files})
def mainBody : Term :=
  let gate (write p : Term) : Term := App Q1 (App Q1 (Ref "Front_2f_Gate_2f_impl_3a_Gate.main") write) p
  Prj (Mat "Nil" (Mat "()" (gate (Lam Q1 (ctor "Front_2f_Gate_2f_impl_3a_Written.refused" [Var 0])) (ctor "Nil" [])) Efq)
    (Mat "Con" (Prj (Lam Q2 (Prj (Lam Q1 (Mat "()" (gate (Lam Q1 (App Q1 (App Q1 (Ref writeName) (Var 2)) (Var 0)))
      (ctor "Con" [Var 1, Var 0])) Efq))))) Efq))

-- what the theorem asks of main.bend's book B, about the program S of src/front.bend, and that B lacks: the defs of S, as S has
-- them, under the names that missingWhole's walk finds, and the main and the parser above
def missing (B S : Book) : List String :=
  let ps := namesIn B S.defs [("main", mainName)]
  let (s1, s2) := (first ps, second ps)
  need (swaps s1) "names of the front end" ++ (need (swaps s2) "names of the front end in main.bend's book" ++
  (need (other s2 (other s1 "main") == mainName) "the front end's main" ++
  ((match B.get mainName with | some d => need (d.v == mainBody) mainName | none => [mainName]) ++
  ((match B.get writeName with
    | some d => need (d.T == All Q1 (word8) Gate.frontEnd) writeName | none => [writeName]) ++
  lacks B s2 ((S.defs.map (Rename.defn (other s1))).map (Rename.defn (other s2)))))))

-- the parser for the command 'M', as the gate gets it from main
def writer : Term := App Q1 parser (Var 0)

theorem parser_has {B : Book} (hT : Contains B baseTypes) (cl : Book.Closed B) (h : Book.get B writeName = some d)
    (e : d.T = All Q1 word8 Gate.frontEnd) : Has B parser Gate.frontEnd := by
  have hr := Has.ref h
  rw [e] at hr
  have hb : Has B (byte 77) word8 := (plain_bits (n := 8)).has (typed_bits hT cl)
  exact ⟨fun s => by simp only [parser, Term.sub, hb.closed s], live_app.2 ⟨hr.live, fun _ => hb.live⟩, .app hr.typed hb.typed⟩

theorem writer_has {B : Book} (h : Has B parser Gate.frontEnd) : Has B (Lam Q1 writer) Gate.frontEnd := by
  have t : Typed B [listBytes] parser Gate.frontEnd := by
    have := typed_sub (σ := Term.Var) (Δ := [listBytes]) h.typed (fun i A hi => by simp at hi)
    rwa [h.closed, show Term.sub Term.Var Gate.frontEnd = Gate.frontEnd from rfl] at this
  refine ⟨fun s => ?_, ?_, .lam rfl (by simp) (.app t (show Typed B [listBytes] (Var 0) listBytes from .var (A := listBytes) rfl))⟩
  · simp [writer, Term.sub, Subst.up, h.closed s.up]
  · have lp : Term.live ⟨B, B.length, [], [none], []⟩ true parser = true := live_up h.live
    have c := ok_called (cs := []) (ts := [none]) (hs := []) (ok_app (q := Q1) (x := Var 0) |>.2 (live_ok lp))
    have u : Term.uses parser 0 = 0 := closed_uses h.closed
    simp only [Term.Live, Term.live, Quan.allows, Bool.and_eq_true, Guard.bind]
    refine ⟨by simp [writer, Term.uses, u, Quan.live], ?_⟩
    simp only [writer, Term.live, Bool.and_eq_true]
    exact ⟨⟨by simpa using c, live_mono lp⟩, by simp⟩

end Front

open Supersolver.Link Server

sound theorem trusted_front {B S : Book} (hc : Book.check B = .ok ()) (hB : Trusted.missing B = []) (hG : Gate.missing B = [])
    (hS : Front.missing B (prune S) = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hw : Runs B (wasmRun f wc (write (prune S)) e) (resultOf w))
    (run : Runs B (wasmRun f' w (77 :: files) e') (resultOf m))
    (no : ¬ Sound.utf "Error: " <+: m) :
    ∃ p, Runs B (compileOf p) (bytes m) ∧ ∀ nm, Sound.Quans nm → ∃ ds, Runs B (App Q1 Front.parser (bytes files)) (Gate.bookOfDefs nm ds) ∧
      ∃ js, ((Gate.without ds js).map (·.k)).Nodup ∧ Book.WellTyped (Book.of (Gate.without ds js)) ∧ Book.Live (Book.of (Gate.without ds js)) ∧
        Runs B (Gate.readOf p) (Rename.term impl (Form.some (Sound.defsF nm (Gate.without ds js)))) ∧
          (∀ d ∈ Gate.without ds js, Gate.misses js d.T ∧ Gate.misses js d.v) ∧ ∀ k ∈ js, nm.to k ≠ Sound.utf "main" := by
  simp only [Front.missing, List.append_eq_nil_iff] at hS
  generalize namesIn B (prune S).defs [("main", Front.mainName)] = ps at hS
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hS
  have m1 := need_nil m1
  have m2 := need_nil m2
  have m3 := need_nil m3
  simp only [beq_iff_eq] at m3
  have cl := hc.2.1
  -- the run of the module is one of the program
  have hB' := Trusted.of_missing hB
  obtain ⟨_, hi⟩ := self_host hc hB hs hw
  obtain ⟨n, v, st, hv, hu⟩ := hc.no_wrong_result hB' hi run
  cases unbytes_eq hu
  -- and one of its defs in main.bend's book
  have r := Rename.runs_term (swaps_ok m2) (Rename.runs_term (swaps_ok m1) ⟨n, st, hv⟩)
  simp only [start, Rename.term, term_bytes (swaps_fixed m1), term_bytes (swaps_fixed m2), m3] at r
  have r : Runs B (App Q1 (Ref Front.mainName) (bytes (77 :: files))) (bytes m) :=
    have ⟨n, s, hv⟩ := r
    ⟨n, s.sub (get_contains (lacks_nil m6)), hv.sub (get_contains (lacks_nil m6))⟩
  -- main gives the parser to the gate
  obtain ⟨d, hd, e⟩ := typed_nil m4
  obtain ⟨dw, hdw, ew⟩ := typed_nil m5
  have ev : Eval B (App Q1 (Ref Front.mainName) (bytes (77 :: files))) (Gate.answerOf (Lam Q1 Front.writer) files) :=
    Eval.walk (xs := [(Q1, bytes (77 :: files))]) hd (.cons (fun _ => value_bytes) .nil) (by
      rw [e]
      simp [Front.mainBody, Front.writer, Gate.answerOf, bytes, list, walk, ctor, bindsAt, Quan.live, Quan.fld, takes, unspine, Term.node,
        Term.sub, Env.sub, Term.spine]
      exact ⟨data_iff.2 data_byte, rfl, rfl⟩)
  have hG' : Contains B gateLaw.defs := fun d m => Law.holds (List.append_eq_nil_iff.1 hG).1 d m
  have hT : Contains B baseTypes := fun d m => hG' d (by simp [gateLaw, m])
  have run : Runs B (Gate.answerOf (Lam Q1 Front.writer) files) (bytes m) := .of_steps (.step ev .refl) r
  have hp := Front.parser_has hT cl hdw ew
  obtain ⟨p, r, h⟩ := Gate.law hc hG (Front.writer_has hp) run no
  refine ⟨p, r, fun nm q => ?_⟩
  obtain ⟨ds, r, h⟩ := h nm q
  have r := Runs.of_steps (.step (.beta rfl (fun _ => value_bytes) (by simp)) .refl) r
  refine ⟨ds, ?_, h⟩
  simpa [Front.writer, Term.inst, Term.sub, Subst.one, hp.closed _] using r
