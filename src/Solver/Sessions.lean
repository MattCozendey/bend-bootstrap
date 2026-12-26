import Solver.Verdict
import Solver.Answered
import Solver.Sound.Session
import Joining.Server

-- Sessions
-- ========
--
-- found_sessions: the solver's program with commands (src/Solver/Core/serve.bend) judged each def of the book, in any
-- number of sessions, so the book is right. The model of WASM runs the module as the program (no_wrong_trace), this run
-- is one of the program in Lean (Turns.lean), and so one of its defs in main.bend's book B, where the proof of
-- Law.Session (src/Solver/Core/run_law.bend) says what a 1 owes. missingSession: what this asks of B.

open Quan Term

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Supersolver

-- What is missing
-- ---------------

-- the names of serve.bend's own defs and constructors have no file in the program's book S, and this one in main.bend's
def servePlace : String := "Solver_2f_Core_2f_serve_3a_"
def serveNames : List String := ["main", "Live", "Live.arms", "Live.turn", "Live.start", "Do", "End"]

def fromServe (s : String) : String := if serveNames.contains s then servePlace ++ s else fromSolver s
def toServe (s : String) : String := (cut servePlace s).getD (toSolver s)
def serveSwap (names : Std.HashSet String) : String → String := swap names.contains fromServe toServe

-- main is i => Live.start(U32.to_nat(4294967295), i)
def serveBody : Term := Lam Q1 (App Q1 (App Q1 (Ref (servePlace ++ "Live.start")) serverTurns) (Var 0))

-- the law, by name and type: the proof in src/Solver/Core/proofs/serve.bend, of Law.Session(Live.start)
def sessionName : String := "Solver_2f_Core_2f_proofs_2f_serve_3a_session__is__right"
def sessionType : Term :=
  App Q1 (Ref (theorySwap "Law.Session")) (Lam Q1 (Lam Q1 (App Q1 (App Q1 (Ref (servePlace ++ "Live.start")) (Var 1)) (Var 0))))

-- the names that no renaming may move here, besides those of fixed
def turnNames : List String := ["Nat", "U32.to__nat", "U32.lit4294967295"]

-- what found_sessions asks of the book B of src/main.bend, about the book S of the program, and that B lacks: the law of
-- the program, the theory and the reader; the program's defs, as S has them; and what says that a run of a module is one
-- of its program (traceLaw, compileLaw of src/Joining/Promises.lean)
def missingSession (B S : Book) : List String :=
  let σ := serveSwap (namesOf S)
  moves σ ++ (lacks B (S.defs.map (Rename.defn σ)) ++
  ((["main", "Do"].filter fun k => σ k != servePlace ++ k) ++
  ((match B.get (servePlace ++ "main") with
    | some d => if d.v == serveBody then [] else ["the main of serve.bend"]
    | none => ["the main of serve.bend"]) ++
  (moves theorySwap ++ (lacks B ((theoryVersion ++ reader ++ [«baseVersion.U32.lit4294967295»]).map (Rename.defn theorySwap)) ++
  ((turnNames.filter fun k => theorySwap k != k) ++
  ((if theorySwap (servePlace ++ "Do") == "Do" then [] else ["Do"]) ++
  ((match B.get sessionName with
    | some d => if d.T == sessionType then [] else [sessionName ++ ", of the type of Law.Session"]
    | none => [sessionName]) ++
  (traceLaw.missing B ++ compileLaw.missing B)))))))))

-- A session under other names
-- ---------------------------

open Server (Talk)

theorem talk_term (h : Rename.Ok σ) (hf : ∀ s ∈ fixed, σ s = s)
    (hs : ∀ k d, Book.get (Rename.book σ S) k = some d → Book.get B k = some d) (k : Talk S go t qs rs) :
    Talk B (σ go) (Rename.term σ t) qs rs := by
  have u : σ "()" = "()" := hf _ (by simp [fixed])
  have up {t v} (r : Runs S t v) : Runs B (Rename.term σ t) (Rename.term σ v) :=
    have ⟨n, s, hv⟩ := Rename.runs_term h r
    ⟨n, s.sub hs, hv.sub hs⟩
  induction k with
  | last r => exact .last (by simpa [ctor, Rename.term, u, term_bytes hf] using up r)
  | next r _ ih => exact .next (by simpa [ctor, Rename.term, u, term_bytes hf] using up r) (by simpa [Rename.term, term_bytes hf] using ih)

theorem talk_eval (e : Eval B t u) (k : Talk B go t qs rs) : Talk B go u qs rs := by
  have down {v} (r : Runs B t v) : Runs B u v := by
    obtain ⟨n, s, hv⟩ := r
    cases s with
    | refl => exact (eval_value e hv).elim
    | step e' s => rw [eval_det e e']; exact ⟨_, s, hv⟩
  cases k with
  | last r => exact .last (down r)
  | next r k => exact .next (down r) k

-- What the law's functions make of it
-- -----------------------------------

section
open _root_.Protocol Sound

variable {C : Book} (cl : Book.Closed C) (hT : Contains C theoryVersion)
include cl hT

local macro "th" d:term : term => `(hT $d (by simp [theoryVersion]))

theorem live_said (k : Talk C "Do" t qs rs) (hr : rs[0]? = some r) : Pars C (App Q1 (Ref "Live.said") t) (bytes r) := by
  have go {k} (h : Runs C t (ctor "Do" [bytes r, k])) : Pars C (App Q1 (Ref "Live.said") t) (bytes r) :=
    pars_trans (pars_app .refl (h.pars cl)) (pars_call (xs := [(Q1, _)]) cl (th «theoryVersion.Live.said») (by simp only [«theoryVersion.Live.said»]; walks))
  cases k with
  | last h => simp at hr; subst hr; exact go h
  | next h _ => simp at hr; subst hr; exact go h

-- Live.reply(before, t, a)
def nextOf (before : List (List UInt8)) (t : Term) (a : List UInt8) : Term :=
  App Q1 (App Q1 (App Q1 (Ref "Live.reply") (Form.texts before)) t) (bytes a)

theorem live_reply (k : Talk C "Do" t (before ++ a :: after) rs) (hr : rs[before.length + 1]? = some r) : Pars C (nextOf before t a) (bytes r) := by
  have hk := th «theoryVersion.Live.reply»
  induction before generalizing t rs with
  | nil =>
    cases k with
    | @next _ s k _ _ _ h l =>
      refine pars_trans (pars_app (pars_app .refl (h.pars cl)) .refl) (pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk
        (u := App Q1 (Ref "Live.said") (App Q1 k (bytes a))) (by simp only [«theoryVersion.Live.reply»]; walks)) (live_said cl hT l (by simpa using hr)))
  | cons q before ih =>
    cases k with
    | @next _ s k _ _ _ h l =>
      refine pars_trans (pars_app (pars_app .refl (h.pars cl)) .refl) (pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk
        (u := nextOf before (App Q1 k (bytes q)) a) (by simp only [«theoryVersion.Live.reply», nextOf]; walks)) (ih l (by simpa using hr)))

-- the reply to a, after the requests before, in the session that begins with the first of them
theorem reply_pars (k : Talk C "Do" (App Q1 (App Q1 (Ref m) serverTurns) (bytes q)) more rs) (e : q :: more = before ++ a :: after)
    (hr : rs[before.length]? = some r) : Pars C (replyOf before (bytes a) (beginOf m serverTurns)) (bytes r) := by
  have b {i} : Pars C (App Q1 (beginOf m serverTurns) (bytes i)) (App Q1 (App Q1 (Ref m) serverTurns) (bytes i)) :=
    .step (.beta par_refl par_refl) (by simp [Term.inst, Term.sub, Subst.one, serverTurns]; exact .refl)
  have hk := th «theoryVersion.Session.reply»
  cases before with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk (u := App Q1 (Ref "Live.said") (App Q1 (beginOf m serverTurns) (bytes q)))
      (by simp only [«theoryVersion.Session.reply»]; walks)) (pars_trans (pars_app .refl b) (live_said cl hT k (by simpa using hr)))
  | cons p before =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk (u := nextOf before (App Q1 (beginOf m serverTurns) (bytes q)) a)
      (by simp only [«theoryVersion.Session.reply», nextOf]; walks)) (pars_trans (pars_app (pars_app .refl b) .refl) (live_reply cl hT k (by simpa using hr)))
end

-- The law
-- -------

-- what a def of the book bk is, when a session gave the byte 1 for the index i
def Judge (bk : Book) (i : Nat) : Prop :=
  ∃ d, bk.defs[i]? = some d ∧ Sound.DefGood bk.defs i d ∧ Book.index (Book.of bk.defs) d.k = some i

theorem filter_nil {ks : List String} {f : String → Bool} (h : ks.filter f = []) (m : k ∈ ks) : f k = false := by
  simpa using List.filter_eq_nil_iff.1 h k m

theorem answered_good (hc : Book.Sound B) (hB : Trusted.missing B = []) (hm : missingSession B (prune S) = []) (hw : Compiled B S w)
    (ha : Answered B w bk i) : Judge bk i := by
  obtain ⟨before, after, at0, count, rs, r, j, ⟨f, e, q, more, eq, run⟩, hs, hr, h1, rfl⟩ := ha
  simp only [missingSession, List.append_eq_nil_iff] at hm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hm
  have hB' := Trusted.of_missing hB
  have cl := hc.2.1
  have kσ : Rename.Ok (serveSwap (namesOf (prune S))) := swap_ok m1
  have kθ : Rename.Ok theorySwap := swap_ok m5
  -- the run is one of the program
  obtain ⟨fuel, wc, k, f', e', hi, hw⟩ := hw
  obtain ⟨_, hi⟩ := self_host hc hB hi hw
  obtain ⟨n, hn⟩ := hc.compiles_build hB' m11 hi
  obtain ⟨ns, t⟩ := hc.no_wrong_trace hB' m10 hn run
  have hb : Contains B baseVersion := fun d m => Law.holds m10 d (by simp [traceLaw, m])
  have hE : Contains B sessionVersion := fun d m => Law.holds m10 d (by simp [traceLaw, m])
  have talk := Server.talk_of_trace (trace_in hB' cl hb hE t)
  -- and of its defs in B, and in B under the names of the theory
  have talk := talk_term kσ (moves_nil m1) (get_contains (lacks_nil m2)) talk
  have e1 : serveSwap (namesOf (prune S)) "main" = servePlace ++ "main" := by simpa using filter_nil m3 (k := "main") (by simp)
  have e2 : serveSwap (namesOf (prune S)) "Do" = servePlace ++ "Do" := by simpa using filter_nil m3 (k := "Do") (by simp)
  let C := Rename.book theorySwap B
  have talk : Talk C _ _ _ _ := talk_term kθ (moves_nil m5) (fun _ _ h => h) talk
  have e3 : theorySwap (servePlace ++ "Do") = "Do" := by
    revert m8; split
    · rename_i h; intro _; simpa using h
    · intro h; cases h
  rw [e2, e3] at talk
  simp only [start, Rename.term, term_bytes (moves_nil m1), term_bytes (moves_nil m5), e1] at talk
  -- main is a call of Live.start
  have hC := Rename.contains_book kθ (lacks_nil m6)
  have t1 : theorySwap "Nat" = "Nat" := by simpa using filter_nil m7 (k := "Nat") (by simp [turnNames])
  have t2 : theorySwap "U32.to__nat" = "U32.to__nat" := by simpa using filter_nil m7 (k := "U32.to__nat") (by simp [turnNames])
  have t3 : theorySwap "U32.lit4294967295" = "U32.lit4294967295" := by simpa using filter_nil m7 (k := "U32.lit4294967295") (by simp [turnNames])
  obtain ⟨d, hd, hv⟩ : ∃ d, Book.get B (servePlace ++ "main") = some d ∧ d.v = serveBody := by
    revert m4; split
    · rename_i d e; intro h; refine ⟨d, e, ?_⟩; revert h; split
      · rename_i e; intro _; simpa using e
      · intro h; cases h
    · intro h; cases h
  have hd' : Book.get C (theorySwap (servePlace ++ "main")) = some (Rename.defn theorySwap d) := by
    simp only [C]; rw [Rename.get_book kθ, kθ.inv, hd]; rfl
  have hv' : (Rename.defn theorySwap d).v = Lam Q1 (App Q1 (App Q1 (Ref (theorySwap (servePlace ++ "Live.start"))) serverTurns) (Var 0)) := by
    simp only [Rename.defn, hv, serveBody, serverTurns, Rename.term, t2, t3]
  have talk := talk_eval (Eval.walk (xs := [(Q1, bytes q)]) (u := App Q1 (App Q1 (Ref (theorySwap (servePlace ++ "Live.start"))) serverTurns) (bytes q))
    hd' (.cons (fun _ => value_bytes) .nil)
    (by rw [hv']; simp [serverTurns, walk, bindsAt, Quan.live, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine])) talk
  -- the law there
  have hCode : Sound.Code C := ⟨Rename.typed_book kθ hc.1, Rename.live_book kθ hc.2, fun d hd => hC d (by simp [hd])⟩
  obtain ⟨l, hl, hT⟩ : ∃ d, Book.get B sessionName = some d ∧ d.T = sessionType := by
    revert m9; split
    · rename_i d e; intro h; refine ⟨d, e, ?_⟩; revert h; split
      · rename_i e; intro _; simpa using e
      · intro h; cases h
    · intro h; cases h
  have hl' : Book.get C (theorySwap sessionName) = some (Rename.defn theorySwap l) := by
    simp only [C]; rw [Rename.get_book kθ, kθ.inv, hl]; rfl
  have hT' : (Rename.defn theorySwap l).T = Sound.sessionT (theorySwap (servePlace ++ "Live.start")) := by
    simp only [Rename.defn, hT, sessionType, Rename.term, kθ.inv, Sound.sessionT]
  have hN : Has C serverTurns (Ref "Nat") := by
    have a := Has.ref (hC «theoryVersion.U32.to__nat» (by simp [theoryVersion]))
    have b := Has.ref (hC «baseVersion.U32.lit4294967295» (by simp))
    exact ⟨fun _ => rfl, live_app.2 ⟨a.live, fun _ => b.live⟩, .app a.typed b.typed⟩
  have p := reply_pars hCode.lv.1 (fun d hd => hC d (by simp [hd])) talk eq.symm hr
  exact Sound.session_good (fun d hd => hC d (by simp [hd])) hl' hT' hN hs p h1

theorem found_sessions : found_sessions_statement missingSession := by
  intro B S w hc hB hm hw bk ha
  have g i (h : i < bk.defs.length) : Judge bk i := answered_good hc hB hm hw (ha i h)
  obtain ⟨ds, lib, rfl⟩ := bk
  refine ⟨?_, Sound.good_book fun n d e => ?_⟩
  · rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij e
    simp only [List.length_map] at hi hj
    obtain ⟨c, c1, -, c2⟩ := g i hi
    obtain ⟨d, d1, -, d2⟩ := g j hj
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] at c1 d1
    subst c1 d1
    simp only [List.getElem_map] at e
    rw [e, d2, Option.some.injEq] at c2
    omega
  · obtain ⟨c, c1, h, -⟩ := g n (List.getElem?_eq_some_iff.1 e).1
    cases c1.symm.trans e
    exact h

end Supersolver
