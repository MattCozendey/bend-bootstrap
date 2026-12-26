import Solver.Whole.Reply
import Solver.Generated.Turns

-- Found
-- =====
--
-- The book of Whole.lean, from the proofs of Law.Found, Law.Readable and Law.Whole and from what the program's reply is.
-- Program.lean gives the rest: that a run of the module is a run of the program (Replies below).

open Quan Term

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace Sound

open Supersolver

private def row : Term := ctor "Row" [Var 0, Var 1, Var 2, Var 3]
wreds! page_found ["Row.gives", "Row.world", "Lists"] := [("Some", cl "Page.Found" [(Q1, ctor "Some" [ctor "Reply" [Var 0, Var 1, Var 2]]), (Q1, Var 3), (Q1, Var 4)])]
wreds! row_gives := [("all", cl "Row.gives" [(Q1, row), (Q1, Var 4), (Q1, Var 5)])]
wreds! row_world ["Lists"] := [("all", cl "Row.world" [(Q1, row), (Q1, Var 4), (Q1, Var 5)])]
wreds! lists := [("Con", cl "Lists" [(Q0, Var 0), (Q1, ctor "Con" [Var 1, Var 2]), (Q1, Var 3)])]
wreds! law_found ["Asks", "Found.Def", "Page.Found", "Sent.after", "Cmds.read", "reply_3a_Reply.read", "Instance.fill"] := [("all", cl "Law.Found" [(Q1, Var 0)])]
wreds! law_readable ["Sent.after", "Cmds.read", "reply_3a_Reply.read"] := [("all", «turnsVersion.readable».2)]
wreds! asks ["Question.Names", "question__at", "tag", "Defs.count", "Nat.is__lt"] := [("all", cl "Asks" [(Q1, Var 0), (Q1, Var 1), (Q1, Var 2), (Q1, Var 3)])]
wreds! question_at := [("Zero", cl "question__at" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Zero" [])]), ("Succ", cl "question__at" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Succ" [Var 2])])]
wreds! question_names ["Names.Def"] := [("all", cl "Question.Names" [(Q1, ctor "Question" [Var 0, Var 1]), (Q1, Var 2)])]
wreds! names_def := [("Con", cl "Names.Def" [(Q1, ctor "Con" [ctor "Asked" [Var 0, Var 1], Var 2]), (Q1, Var 3)])]
wreds! tag_of ["Asked.tag"] := [("all", cl "tag" [(Q1, ctor "Question" [Var 0, Var 1]), (Q1, Var 2)])]
wreds! asked_tag ["Asked.tag.if", "Position.is__eq"] := [("Con", cl "Asked.tag" [(Q1, ctor "Con" [ctor "Asked" [Var 0, Var 1], Var 2]), (Q2, Var 3), (Q1, Var 4)])]
wreds! asked_if := each Forms.bool fun b => cl "Asked.tag.if" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
wreds! position_eq ["Name.is__eq", "Bool.and"] := [("proven", cl "Position.is__eq" [(Q1, ctor "Position" [Var 0, ctor "Claim.Proven" []]), (Q1, ctor "Position" [Var 1, ctor "Claim.Proven" []])])]
wreds! and_true := each Forms.bool fun b => cl "Bool.and" [(Q1, b), (Q1, ctor "True" [])]
wreds! inst_fill ["Defs.fill"] := [("all", cl "Instance.fill" [(Q1, ctor "Instance" [Var 0, Var 1]), (Q1, Var 2)])]
wvals eitherV := cl "Either" [(Q0, Lab "Q1"), (Q0, Lab "Q1"), (Q0, Var 0), (Q0, Var 1)]
wvals consV := cl "List" [(Q0, Lab "Q2"), (Q0, Var 0)]
wvals replyV := Ref "Reply"
wvals rowV := Ref "Row"
wvals questionV := Ref "Question"
wvals askedV' := Ref "Asked"
wvals positionV := Ref "Position"
wvals claimV := Ref "Claim"
wvals impliedV := Ref "ImpliedVerdict"
wvals instV := Ref "Instance"
wvals tagV := Ref "Tag"

variable {B : Book} [Whole B]

-- Values
-- ------

def eitherQ (X Y : Qt B) : Qt B := ⟪"Either" Q0 (mk B (Lab "Q1")) Q0 (mk B (Lab "Q1")) Q0 X Q0 Y⟫

theorem left_val {X Y : Qt B} (h : Val v X) : Val (ctor "Inl" [v]) (eitherQ X Y) := by
  refine (eitherV.iff (l := [X, Y])).2 ?_
  simp only [eitherV.arms, arms_cons, arms_nil, fields_val, fields_end]
  exact .inl ⟨_, rfl, _, _, rfl, h, rfl⟩
theorem right_val {X Y : Qt B} (h : Val v Y) : Val (ctor "Inr" [v]) (eitherQ X Y) := by
  refine (eitherV.iff (l := [X, Y])).2 ?_
  simp only [eitherV.arms, arms_cons, arms_nil, fields_val, fields_end]
  exact .inr (.inl ⟨_, rfl, _, _, rfl, h, rfl⟩)

theorem tup_inj {a b : Term} {c d : Qt B} (h : mk B (Tup Q1 a b) = qTup Q1 c d) : mk B a = c ∧ mk B b = d := qTup_inj h

-- a list whose class has the item f in it: a proof of Lists, and f is the class of a value
theorem lists_val {A : Term} {f tl : Qt B} : ∀ {xs : List (Qt B)} {V : Term}, Val V (mk B (listT A)) → mk B V = conQ xs (qCtor "Con" [f, tl]) →
    ∃ F, Val F (mk B A) ∧ mk B F = f ∧ ∃ m, Val m (⟪"Lists" Q0 (mk B A) Q1 (mk B V) Q1 f⟫) := by
  intro xs
  induction xs with
  | nil =>
    intro V hV e
    have h := (consV.iff (l := [mk B A])).1 hV
    simp only [consV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at h
    rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, F, _, rfl, hF, R, _, rfl, hR, rfl⟩
    · exact (nil_con e).elim
    · have e : mk B _ = qCtor "Con" [f, tl] := e
      have h1 := (tup_inj e).2
      have h2 := (tup_inj h1).1
      refine ⟨F, hF, h2, _, (left_val (v := Rfl) (Y := ⟪"Lists" Q0 (mk B A) Q1 (mk B R) Q1 f⟫) ?_).to (lists.Con (mk B A) (mk B F) (mk B R) f).symm⟩
      · exact (val_eql (l := [mk B A, mk B F, mk B R, f]) (a := Var 1) (b := Var 3) (T := Var 0)).2 ⟨rfl, h2⟩
  | cons x xs ih =>
    intro V hV e
    have h := (consV.iff (l := [mk B A])).1 hV
    simp only [consV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at h
    rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, F, _, rfl, hF, R, _, rfl, hR, rfl⟩
    · exact (nil_con e).elim
    · have e : mk B _ = qCtor "Con" [x, conQ xs (qCtor "Con" [f, tl])] := e
      have h1 := (tup_inj e).2
      obtain ⟨G, hG, e2, m, hm⟩ := ih hR (tup_inj (tup_inj h1).2).1
      exact ⟨G, hG, e2, _, (right_val (X := den [mk B A, mk B F, mk B R, f] (Eql (Var 1) (Var 3) (Var 0))) hm).to (lists.Con (mk B A) (mk B F) (mk B R) f).symm⟩

-- a value of Page.Found, from a reply that is a value and has the found row
theorem page_val (nm : Naming) {R : Term} {xs : List (Qt B)} {f ys left done : Qt B} {p : Nat} {bodies : List Term} (hR : Val R (mk B (Ref "Reply")))
    (hf : FoundRow nm p bodies f) (e : mk B R = qCtor "Reply" [conQ xs (qCtor "Con" [f, ys]), left, done]) :
    ∃ v, Val v (⟪"Page.Found" Q1 (qCtor "Some" [mk B R]) Q1 (mk B (Form.nat p)) Q1 (mk B (termsF nm bodies))⟫) := by
  have h := (replyV.iff (l := [])).1 hR
  simp only [replyV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at h
  obtain ⟨_, rfl, rows, _, rfl, hrows, L, _, rfl, _, D, _, rfl, _, rfl⟩ := h
  have e1 := (tup_inj (tup_inj e).2).1
  obtain ⟨F, hF, eF, m, hm⟩ := lists_val (A := Ref "Row") hrows e1
  obtain ⟨us, vs, hs, rfl⟩ := hf
  have h := (rowV.iff (l := [])).1 hF
  simp only [rowV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at h
  obtain ⟨_, rfl, A, _, rfl, hA, V, _, rfl, hV, W, _, rfl, hW, H, _, rfl, _, rfl⟩ := h
  have eF' : mk B _ = qCtor "Row" [mk B (Form.nat p), qCtor "Verdict.Found" [], conQ us (qCtor "Con" [mk B (termsF nm bodies), vs]), hs] := eF
  have f1 := (tup_inj eF').2
  have eA := (tup_inj f1).1
  have f2 := (tup_inj f1).2
  have eV := (tup_inj f2).1
  have eW := (tup_inj (tup_inj f2).2).1
  obtain ⟨_, _, _, w, hw⟩ := lists_val (A := termsT) hW eW
  let r : Term := ctor "Row" [A, V, W, H]
  let l : List (Qt B) := [mk B A, mk B V, mk B W, mk B H, mk B (Form.nat p), qCtor "Verdict.Found" []]
  let l' : List (Qt B) := [mk B A, mk B V, mk B W, mk B H, mk B (Form.nat p), mk B (termsF nm bodies)]
  have g1 : Val (ctor "Tuple" [Rfl, Rfl]) (⟪"Row.gives" Q1 (mk B r) Q1 (mk B (Form.nat p)) Q1 (qCtor "Verdict.Found" [])⟫) := by
    refine (sigma_val (l := l) (p := Q0) (X := den l (Eql (Var 0) (Var 4) (Ref "Nat"))) (C := Eql (Var 2) (Var 6) (Ref "Verdict")) ?_ ?_).to (row_gives.all _ _ _ _ _ _).symm
    · exact val_eql.2 ⟨rfl, eA⟩
    · exact val_eql.2 ⟨rfl, eV⟩
  have g2 : Val (ctor "Tuple" [Rfl, w]) (⟪"Row.world" Q1 (mk B r) Q1 (mk B (Form.nat p)) Q1 (mk B (termsF nm bodies))⟫) := by
    refine (sigma_val (l := l') (p := Q0) (X := den l' (Eql (Var 0) (Var 4) (Ref "Nat"))) (C := cl "Lists" [(Q0, termsT), (Q1, Var 3), (Q1, Var 6)]) ?_ ?_).to (row_world.all _ _ _ _ _ _).symm
    · exact val_eql.2 ⟨rfl, eA⟩
    · exact hw
  let lp : List (Qt B) := [mk B rows, mk B L, mk B D, mk B (Form.nat p), mk B (termsF nm bodies)]
  have g3 := sigma_val (l := mk B r :: mk B m :: mk B r :: lp) (p := Q0) (C := cl "Row.world" [(Q1, Var 1), (Q1, Var 7), (Q1, Var 8)]) g1 (by exact g2)
  refine ⟨_, (sigma_val (l := lp) (p := Q0) (X := mk B (Ref "Row")) hF (sigma_val (l := mk B r :: lp) (p := Q0) (a := m) (b := ctor "Tuple" [ctor "Tuple" [Rfl, Rfl], ctor "Tuple" [Rfl, w]]) ?_ ?_)).to (page_found.Some _ _ _ _ _).symm⟩
  · rw [eF]; exact hm
  · let body : Term := cl "Sigma" [(Q0, Lab "Q1"), (Q0, Lab "Q1"), (Q0, cl "Row.gives" [(Q1, Var 0), (Q1, Var 6), (Q1, ctor "Verdict.Found" [])]),
      (Q0, Lam Q0 (cl "Row.world" [(Q1, Var 1), (Q1, Var 7), (Q1, Var 8)]))]
    have e : qApp Q1 (den (mk B m :: mk B r :: lp) (Lam Q1 body)) (mk B r) = den (mk B r :: mk B m :: mk B r :: lp) body := den_beta
    exact g3.to e.symm

-- What was asked
-- --------------

theorem batch_at : ∀ {batch : List (List String)} {p : Nat} {ks : List String}, batch[p]? = some ks →
    ⟪"question__at" Q1 (mk B (batchF batch)) Q1 (mk B (Form.nat p))⟫ = qCtor "Some" [mk B (questionF ks)]
  | [], _, _, h => by simp at h
  | q :: qs, 0, ks, h => by
    have : q = ks := by simpa using h
    subst this; exact question_at.Zero (mk B (questionF q)) (mk B (batchF qs))
  | q :: qs, p + 1, ks, h => (question_at.Succ (mk B (questionF q)) (mk B (batchF qs)) (mk B (Form.nat p))).trans (batch_at (by simpa using h))

def posF (k : String) : Term := ctor "Position" [Form.name k, ctor "Claim.Proven" []]

theorem pos_eq {j k : String} : ⟪"Position.is__eq" Q1 (mk B (posF j)) Q1 (mk B (posF k))⟫ = mk B (Form.bool (decide (j = k))) := by
  refine (position_eq.proven (mk B (Form.name j)) (mk B (Form.name k))).trans ?_
  rw [form_name_eq]
  cases decide (j = k)
  · exact and_true.False
  · exact and_true.True

theorem tag_q : ∀ {ks : List String} {k : String}, k ∈ ks → ∀ {t : Qt B}, ⟪"Asked.tag" Q1 (mk B (list (ks.map askedF))) Q2 (mk B (posF k)) Q1 t⟫ = qCtor "Obey" []
  | j :: ks, k, h, t => by
    refine (asked_tag.Con (mk B (posF j)) (mk B (ctor "Obey" [])) (mk B (list (ks.map askedF))) (mk B (posF k)) t).trans ?_
    rw [pos_eq]
    by_cases e : j = k
    · rw [decide_eq_true e]; exact asked_if.True _ _
    · rw [decide_eq_false e]
      exact (asked_if.False _ _).trans (tag_q ((List.mem_cons.1 h).resolve_left fun h => e h.symm))

theorem names_val : ∀ {ks : List String} {k : String}, k ∈ ks → ∃ v, Val v (⟪"Names.Def" Q1 (mk B (list (ks.map askedF))) Q1 (mk B (Form.name k))⟫)
  | j :: ks, k, h => by
    let l : List (Qt B) := [mk B (posF j), mk B (ctor "Obey" []), mk B (list (ks.map askedF)), mk B (Form.name k)]
    have e := names_def.Con (B := B) (mk B (posF j)) (mk B (ctor "Obey" [])) (mk B (list (ks.map askedF))) (mk B (Form.name k))
    by_cases h' : j = k
    · subst h'
      exact ⟨_, (left_val (v := Rfl) (X := den l (Eql (Var 0) (ctor "Position" [Var 3, ctor "Claim.Proven" []]) (Ref "Position"))) (val_eql.2 ⟨rfl, rfl⟩)).to e.symm⟩
    · obtain ⟨v, hv⟩ := names_val ((List.mem_cons.1 h).resolve_left fun h => h' h.symm)
      exact ⟨_, (right_val hv).to e.symm⟩

theorem list_val {A : Term} : ∀ {xs : List Term}, (∀ x ∈ xs, Val x (mk B A)) → Val (list xs) (mk B (listT A))
  | [], _ => by
    refine (consV.iff (l := [mk B A])).2 ?_
    simp only [consV.arms, arms_cons, arms_nil, fields_val, fields_end]; exact .inl ⟨_, rfl, rfl⟩
  | x :: xs, h => by
    refine (consV.iff (l := [mk B A])).2 ?_
    simp only [consV.arms, arms_cons, arms_nil, fields_val, fields_end]
    exact .inr (.inl ⟨_, rfl, x, _, rfl, h x (.head _), list xs, _, rfl, list_val fun y hy => h y (.tail _ hy), rfl⟩)

theorem name_val (k : String) : Val (Form.name k) (mk B bytesT) := val_bytesT _

theorem claim_val : Val (ctor "Claim.Proven" []) (mk B (Ref "Claim")) := by
  refine (claimV.iff (l := [])).2 ?_
  simp only [claimV.arms, arms_cons, arms_nil, fields_val, fields_end]; exact .inl ⟨_, rfl, rfl⟩

theorem position_val (k : String) : Val (posF k) (mk B (Ref "Position")) := by
  refine (positionV.iff (l := [])).2 ?_
  simp only [positionV.arms, arms_cons, arms_nil, fields_val, fields_end]
  exact .inl ⟨_, rfl, _, _, rfl, name_val k, _, _, rfl, claim_val, rfl⟩

theorem tag_val {k : String} (h : k = "Ignore" ∨ k = "Obey") : Val (ctor k []) (mk B (Ref "Tag")) := by
  refine (tagV.iff (l := [])).2 ?_
  simp only [tagV.arms, arms_cons, arms_nil, fields_val, fields_end]
  rcases h with rfl | rfl
  · exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
  · exact .inl ⟨_, rfl, rfl⟩

theorem asked_val (k : String) : Val (askedF k) (mk B (Ref "Asked")) := by
  refine (askedV'.iff (l := [])).2 ?_
  simp only [askedV'.arms, arms_cons, arms_nil, fields_val, fields_end]
  exact .inl ⟨_, rfl, _, _, rfl, position_val k, _, _, rfl, tag_val (.inr rfl), rfl⟩

theorem question_val (ks : List String) : Val (questionF ks) (mk B (Ref "Question")) := by
  refine (questionV.iff (l := [])).2 ?_
  simp only [questionV.arms, arms_cons, arms_nil, fields_val, fields_end]
  refine .inl ⟨_, rfl, _, _, rfl, list_val ?_, _, _, rfl, tag_val (.inl rfl), rfl⟩
  intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx; exact asked_val k

theorem asks_val {batch : List (List String)} {p : Nat} {ks : List String} (h : batch[p]? = some ks) (hk : k ∈ ks) {ds : Qt B} :
    ∃ v, Val v (⟪"Asks" Q1 ds Q1 (mk B (batchF batch)) Q1 (mk B (Form.nat p)) Q1 (mk B (Form.name k))⟫) := by
  obtain ⟨n, hn⟩ := names_val (B := B) hk
  let l : List (Qt B) := [ds, mk B (batchF batch), mk B (Form.nat p), mk B (Form.name k)]
  let l1 := mk B (questionF ks) :: l
  let l2 := mk B Rfl :: l1
  let l3 := mk B Rfl :: l2
  have h3 : Val (ctor "Inl" [n]) (den l3 (cl "Either" [(Q0, Lab "Q1"), (Q0, Lab "Q1"), (Q0, cl "Question.Names" [(Q1, Var 2), (Q1, Var 6)]),
      (Q0, Eql (cl "Nat.is__lt" [(Q1, ctor "Zero" []), (Q1, cl "Defs.count" [(Q1, Var 3), (Q2, Var 6)])]) (ctor "True" []) (Ref "Bool"))])) :=
    left_val (hn.to (question_names.all (mk B (list (ks.map askedF))) (mk B (ctor "Ignore" [])) (mk B (Form.name k))).symm)
  refine ⟨_, (sigma_val (l := l) (p := Q0) (question_val ks) (sigma_val (l := l1) (p := Q0) (a := Rfl) ?_ (sigma_val (l := l2) (p := Q0) (a := Rfl) ?_ h3))).to (asks.all _ _ _ _).symm⟩
  · exact val_eql.2 ⟨rfl, batch_at h⟩
  · exact val_eql.2 ⟨rfl, (tag_of.all (mk B (list (ks.map askedF))) (mk B (ctor "Ignore" [])) (mk B (posF k))).trans (tag_q hk)⟩

-- The laws, used
-- --------------

theorem either_iff {X Y : Qt B} (h : Val v (eitherQ X Y)) : (∃ a, Val a X) ∨ ∃ a, Val a Y := by
  have h := (eitherV.iff (l := [X, Y])).1 h
  simp only [eitherV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at h
  rcases h with ⟨_, rfl, a, _, rfl, h, _⟩ | ⟨_, rfl, a, _, rfl, h, _⟩
  · exact .inl ⟨a, h⟩
  · exact .inr ⟨a, h⟩

theorem sigma_inv {l : List (Qt B)} {X : Qt B} {p : Quan} {C : Term} (h : Val v (⟪"Sigma" Q0 (mk B (Lab "Q1")) Q0 (mk B (Lab "Q1")) Q0 X Q0 (den l (Lam p C))⟫)) :
    ∃ a b, Val a X ∧ Val b (den (mk B a :: l) C) := by
  have h := (sigmaW.iff (l := [X, den l (Lam p C)])).1 h
  simp only [sigmaW.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at h
  obtain ⟨_, rfl, a, _, rfl, ha, b, _, rfl, hb, _⟩ := h
  exact ⟨a, b, ha, hb.to den_beta⟩

theorem inst_val (ds : List Def) (holes : List String) : Val (instF ds holes) (mk B (Ref "Instance")) := by
  refine (instV.iff (l := [])).2 ?_
  simp only [instV.arms, arms_cons, arms_nil, fields_val, fields_end]
  refine .inl ⟨_, rfl, _, _, rfl, form_defs_val ds, _, _, rfl, list_val ?_, rfl⟩
  intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx; exact name_val k

theorem batch_val (batch : List (List String)) : Val (batchF batch) (mk B (listT (Ref "Question"))) :=
  list_val fun x hx => by obtain ⟨ks, _, rfl⟩ := List.mem_map.1 hx; exact question_val ks

theorem nothing_val : Val nothingF (mk B (Ref "ImpliedVerdict")) := by
  refine (impliedV.iff (l := [])).2 ?_
  simp only [impliedV.arms, arms_cons, arms_nil, fields_end]
  first | exact .inl ⟨_, rfl, rfl⟩ | exact .inr (.inl ⟨_, rfl, rfl⟩) | exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))

theorem texts_val (cs : List (List UInt8)) : Val (Form.texts cs) (mk B (listT bytesT)) :=
  list_val fun x hx => by obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx; exact val_bytesT c

theorem terms_val (nm : Naming) (ts : List Term) : Val (termsF nm ts) (mk B termsT) :=
  list_val fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact (val_term (l := []) nm).2 ⟨t, rfl⟩

theorem nat_val (n : Nat) : Val (Form.nat n) (mk B (Ref "Nat")) := (val_nat (l := [])).2 ⟨n, rfl⟩

theorem inst_fill_q {ds : List Def} {holes : List String} {bodies : List Term} :
    ⟪"Instance.fill" Q1 (mk B (instF ds holes)) Q1 (mk B (list (bodies.map Form.term)))⟫ = mk B (Form.defs (ds.map (fillDef holes bodies))) := by
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds ++ holes ++ bodies.flatMap names ++ defsNames (ds.map (fillDef holes bodies)))
  simp only [List.mem_append] at hn
  have e1 : defsF nm ds = Form.defs ds := defsF_utf nm fun k hk => hn k (.inl (.inl (.inl hk)))
  have e2 : namesF nm holes = namesT' holes := congrArg list (List.map_congr_left fun k hk => nameF_utf nm (hn k (.inl (.inl (.inr hk)))))
  have e3 : termsF nm bodies = list (bodies.map Form.term) :=
    congrArg list (List.map_congr_left fun t ht => termF_utf nm fun k hk => hn k (.inl (.inr (List.mem_flatMap.2 ⟨t, ht, hk⟩))))
  have e4 : defsF nm (ds.map (fillDef holes bodies)) = Form.defs (ds.map (fillDef holes bodies)) := defsF_utf nm fun k hk => hn k (.inr hk)
  refine (inst_fill.all (mk B (Form.defs ds)) (mk B (namesT' holes)) (mk B (list (bodies.map Form.term)))).trans ?_
  rw [← e1, ← e2, ← e3, ← e4]; exact fill_q nm

-- the proofs of the laws of the program, by the names of their defs, in a book under the names of theoryVersion
structure Laws (B : Book) (found readable whole : String) : Prop where
  found : ∃ d, Book.get B found = some d ∧ d.T = App Q1 (Ref "Law.Found") (Ref "reply")
  readable : ∃ d, Book.get B readable = some d ∧ d.T = «turnsVersion.readable».2
  whole : ∃ d, Book.get B whole = some d ∧ d.T = Ref "Law.Whole"

-- the reply that a run of the module w in the book A gives to the command after the commands `before` is what the def reply of
-- the book B gives, for some number of turns
def Replies (A B : Book) (w : List UInt8) : Prop :=
  ∀ (before after rs : List (List UInt8)) (page r : List UInt8), Serves A w (before ++ page :: after) rs → rs[before.length]? = some r →
    ∃ n, ⟪"reply" Q1 (mk B (Form.nat n)) Q1 (mk B (Form.texts before)) Q1 (mk B (bytes page))⟫ = mk B (bytes r)

theorem found_def {A : Book} {found readable whole : String} (hL : Laws B found readable whole) (hr : Contains B reader) (hw : Replies A B w)
    (h : FoundIn A w bk holes bodies k) :
    ∃ v, Val v (⟪"Found.Def" Q2 (mk B (Form.defs (fill bk holes bodies).defs)) Q2 (mk B (Form.name k))⟫) := by
  obtain ⟨first, pieces, fuel, sent, sentHoles, acts, batch, pages, page, after, rs, r, p, names, hs, hp, hb, ha, hg, hf, hn, hk⟩ := h
  generalize hcs : first ++ beginBook :: pieces.map moreBook ++ openBook fuel sentHoles :: acts.map Act.bytes ++ askBatch batch :: pages = cs at hs hg
  obtain ⟨n, hrep⟩ := hw cs after rs page r hs hg
  have hsent : ⟪"Sent.after" Q1 (⟪"Cmds.read" Q1 (mk B (Form.texts cs))⟫) Q1 (qCtor "Sent.bytes" [qCtor "Nil" []])⟫ =
      qCtor "Sent.asked" [mk B (instF bk.defs holes), mk B (batchF batch), mk B nothingF] := by
    rw [← hcs]; exact sent_q hr hb ha fun c hc => hp c (.tail _ hc)
  let R := mk B (Ref "reply")
  -- the reader reads the reply
  obtain ⟨d, hd, hT⟩ := hL.readable
  obtain ⟨f, hf0⟩ := Has.val (hT ▸ _root_.Has.ref hd)
  obtain ⟨f, hf1⟩ := val_app (hf0.to law_readable.all) (nat_val n)
  obtain ⟨f, hf1⟩ := val_app hf1 (texts_val cs)
  obtain ⟨f, hf1⟩ := val_app hf1 (val_bytesT page)
  obtain ⟨f, hf1⟩ := val_app hf1 (inst_val bk.defs holes)
  obtain ⟨f, hf1⟩ := val_app hf1 (batch_val batch)
  obtain ⟨f, hf1⟩ := val_app hf1 nothing_val
  obtain ⟨f, hf1⟩ := val_app hf1 (val_eql.2 ⟨rfl, hsent⟩)
  have hread : ∃ a, Val a (mk B (Ref "Reply")) ∧ readReplyQ (mk B (instF bk.defs holes)) r = qCtor "Some" [mk B a] := by
    rcases either_iff hf1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · exfalso
      have e := (val_eql.1 ha).2
      have e : mk B (bytes r) = mk B (bytes []) := hrep.symm.trans e
      have := bytes_inj (plain_eq plain_bytes plain_bytes e)
      subst this
      obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hf
      exact absurd h (by simp)
    · obtain ⟨a, b, ha, hb⟩ := sigma_inv ha
      refine ⟨a, ha, Eq.trans ?_ (val_eql.1 hb).2⟩
      exact congrArg (fun x => ⟪"reply_3a_Reply.read" Q1 (mk B (instF bk.defs holes)) Q1 x⟫) hrep.symm
  obtain ⟨a, ha, hread⟩ := hread
  -- it has the found
  obtain ⟨nm, hnm, hh⟩ := reply_found hr (inst_val bk.defs holes) hf
  have hbs : termsF nm bodies = list (bodies.map Form.term) := congrArg list (List.map_congr_left hnm)
  have hpage : ∃ v, Val v (⟪"Page.Found" Q1 (readReplyQ (mk B (instF bk.defs holes)) r) Q1 (mk B (Form.nat p)) Q1 (mk B (termsF nm bodies))⟫) := by
    rcases hh with hh | ⟨xs, fq, ys, left, done, hrow, hh⟩
    · exact (none_some (hh.symm.trans hread)).elim
    · rw [hread]; exact page_val nm ha hrow (qTup_inj (qTup_inj (hread.symm.trans hh)).2).1
  obtain ⟨pv, hpv⟩ := hpage
  -- the law
  obtain ⟨av, hav⟩ := asks_val hn hk (ds := ⟪"Instance.fill" Q1 (mk B (instF bk.defs holes)) Q1 (mk B (termsF nm bodies))⟫)
  obtain ⟨d, hd, hT⟩ := hL.found
  obtain ⟨g, hg0⟩ := Has.val (hT ▸ _root_.Has.ref hd)
  obtain ⟨g, hg1⟩ := val_app (hg0.to (law_found.all R)) (nat_val n)
  obtain ⟨g, hg1⟩ := val_app hg1 (texts_val cs)
  obtain ⟨g, hg1⟩ := val_app hg1 (val_bytesT page)
  obtain ⟨g, hg1⟩ := val_app hg1 (inst_val bk.defs holes)
  obtain ⟨g, hg1⟩ := val_app hg1 (batch_val batch)
  obtain ⟨g, hg1⟩ := val_app hg1 nothing_val
  obtain ⟨g, hg1⟩ := val_app hg1 (val_eql.2 ⟨rfl, hsent⟩)
  obtain ⟨g, hg1⟩ := val_app hg1 (nat_val p)
  obtain ⟨g, hg1⟩ := val_app hg1 (terms_val nm bodies)
  obtain ⟨g, hg1⟩ := val_app hg1 (hpv.to (congrArg (fun x => ⟪"Page.Found" Q1 (⟪"reply_3a_Reply.read" Q1 (mk B (instF bk.defs holes)) Q1 x⟫) Q1 (mk B (Form.nat p))
    Q1 (mk B (termsF nm bodies))⟫) hrep.symm))
  obtain ⟨g, hg1⟩ := val_app hg1 (name_val k)
  obtain ⟨g, hg1⟩ := val_app hg1 hav
  refine ⟨g, hg1.to ?_⟩
  refine congrArg (fun x => ⟪"Found.Def" Q2 x Q2 (mk B (Form.name k))⟫) ?_
  exact (congrArg (fun t => ⟪"Instance.fill" Q1 (mk B (instF bk.defs holes)) Q1 (mk B t)⟫) hbs).trans inst_fill_q

wreds! found_proven ["Proven", "Defs.count"] := [("all", cl "Found.Def" [(Q2, Var 0), (Q2, Var 1)])]

-- one def that is found, alone: it is right in some defs of the book
theorem found_one_of {A : Book} {found readable whole : String} (hL : Laws B found readable whole) (hr : Contains B reader) (hw : Replies A B w)
    (h : FoundIn A w bk holes bodies k) :
    ∃ ks d, Book.get (part (fill bk holes bodies) ks) k = some d ∧
      Book.WellTyped (part (fill bk holes bodies) ks) ∧ Book.Live (part (fill bk holes bodies) ks) := by
  obtain ⟨v, hv⟩ := found_def hL hr hw h
  obtain ⟨a, _, ha, _⟩ := sigma_inv (hv.to (found_proven.all _ _))
  exact proven_val (ds := (fill bk holes bodies).defs) ha

-- the conclusion of found_whole_statement, from the laws and Replies
theorem found_whole_of {A : Book} {found readable whole : String} (hL : Laws B found readable whole) (hr : Contains B reader) (hw : Replies A B w)
    (h : ∀ d ∈ bk.defs, FoundIn A w bk holes bodies d.k) :
    ((fill bk holes bodies).defs.map (·.k)).Nodup ∧ Book.WellTyped (fill bk holes bodies) ∧ Book.Live (fill bk holes bodies) := by
  obtain ⟨d, hd, hT⟩ := hL.whole
  refine whole_book (ds := bk.defs.map (fillDef holes bodies)) hd hT fun d hd => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  have : (fillDef holes bodies c).k = c.k := by rw [fillDef_eq]
  rw [this]; exact found_def hL hr hw (h c hc)

end Sound
