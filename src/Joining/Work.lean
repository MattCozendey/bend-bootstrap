import Joining.Protocol

-- Work
-- ====
--
-- The law of Session/Server/spec.bend that says how little a compile does again
-- (an_untouched_group_is_not_optimized_again), with the premise on the edits in Lean: the def of
-- each name of the group stays the same while the host sends them.

open Quan Term Protocol

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

-- Book.is_apart(ds, ks): the defs of the book ds with the names ks use no other names
def apartOf (ds : Term) (ks : List (List UInt8)) : Term :=
  App Q2 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Book.is__apart") ds) (Form.texts ks)

-- Requests.again(before, edits): the requests before, then C, then edits, then C again, then W, which asks what the last
-- compile made
def againOf (before edits : List (List UInt8)) : Term :=
  App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.again") (Form.texts before)) (Form.texts edits)

-- Reply.put(Reply.made{ms}): the bytes of the reply that tells the sides ms
def madeReply (ms : Term) : Term :=
  App Q1 (Ref "Session_2f_Server_2f_impl_3a_Reply.put") (ctor "Session_2f_Server_2f_impl_3a_Reply.made" [ms])

-- Work.is_new(ms, ks, rt, Known.of(n, ds), ds): none of the sides ms is one of a def of ks that the program of the book ds has
def newOf (n ms : Term) (ks : List (List UInt8)) (ds : Term) : Term :=
  App Q2 (App Q2 (App Q2 (App Q2 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Work.is__new") ms) (Form.texts ks)) runtimeOf)
    (App Q2 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Known.of") n) ds)) ds

namespace Work

variable {B : Book}

-- Requests.book(qs, ds), and Cmd.book(Cmd.read(q), ds)
def bookFrom (qs : List (List UInt8)) (ds : Term) : Term :=
  App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Form.texts qs)) ds
def cmdBook (q : List UInt8) (ds : Term) : Term :=
  App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Cmd.book") (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes q))) ds

theorem ren_texts : Term.ren r (Form.texts qs) = Form.texts qs := plain_texts.ren
theorem sub_texts : Term.sub s (Form.texts qs) = Form.texts qs := plain_texts.sub

macro "leaf_is" d:term : tactic =>
  `(tactic| simp [$d:term, leaf, Turns.texts_nil, Turns.texts_cons, Quan.fld, Term.sub, Env.sub, Term.spine, Subst.up, Term.ren, ren_texts])

theorem book_nil (cl : Book.Closed B) (hS : Contains B serverVersion) : Pars B (bookFrom [] ds) ds := by
  have p := pars_leaf (xs := [(Q1, Form.texts []), (Q1, ds)]) cl (sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Requests.book»)
  rwa [show leaf _ [] _ = ds by leaf_is «serverVersion.Session_2f_Server_2f_spec_3a_Requests.book»] at p

theorem book_cons (cl : Book.Closed B) (hS : Contains B serverVersion) : Pars B (bookFrom (q :: qs) ds) (bookFrom qs (cmdBook q ds)) := by
  have p := pars_leaf (xs := [(Q1, Form.texts (q :: qs)), (Q1, ds)]) cl (sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Requests.book»)
  rwa [show leaf _ [] _ = bookFrom qs (cmdBook q ds) by leaf_is «serverVersion.Session_2f_Server_2f_spec_3a_Requests.book»; rfl] at p

theorem conv_book (c : Conv B ds es) : Conv B (bookFrom qs ds) (bookFrom qs es) := conv_app c

theorem book_append (cl : Book.Closed B) (hS : Contains B serverVersion) :
    Conv B (bookFrom (xs ++ ys) ds) (bookFrom ys (bookFrom xs ds)) := by
  induction xs generalizing ds with
  | nil => exact csym (conv_book ⟨_, book_nil cl hS, .refl⟩)
  | cons x xs ih =>
    exact conv_trans ⟨_, book_cons cl hS, .refl⟩ (conv_trans ih (csym (conv_book ⟨_, book_cons cl hS, .refl⟩)))

theorem unit_has (cl : Book.Closed B) (hb : Contains B baseVersion) : Has B (ctor "Unit" []) (Ref "Unit") := by
  have h1 := bs hb «baseVersion.Unit»
  have h2 := bs hb «baseVersion.Unit.arms»
  refine (plain_ctor (fs := []) nofun).has (typed_pair (A := Enu ["Unit"]) (Bt := App Q1 (Ref "Unit.arms") (Var 0)) (.lab (by simp)) ?_
    (.step (.delta h1 (cl _ _ h1)) .refl))
  exact typed_label (ks := ["()"]) (by simp) (.step (.app (.delta h2 (cl _ _ h2)) par_refl) (.step (.hit par_refl) .refl))

theorem one_ren : sub (Subst.one v) (ren Nat.succ t) = t := by
  rw [sub_ren]; exact sub_var t

-- Book.found(ds), Book.keeps(ks, ds, es), Requests.keep(edits, ks, ds)
def foundOf (ds : Term) : Term :=
  App Q2 (Ref "Session_2f_Server_2f_spec_3a_Book.found") ds
def keepsOf (ks : List (List UInt8)) (ds es : Term) : Term :=
  App Q2 (App Q2 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Book.keeps") (Form.texts ks)) ds) es
def keepOf (edits ks : List (List UInt8)) (ds : Term) : Term :=
  App Q2 (App Q2 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.keep") (Form.texts edits)) (Form.texts ks)) ds

-- the proof that Book.keeps asks for: the defs with the names ks and Book.found are the same in ds and es
theorem has_keeps (cl : Book.Closed B) (hE : Contains B existsVersion) (hS : Contains B serverVersion)
    (cf : Conv B (foundOf es) (foundOf ds))
    (c : ∀ k ∈ ks, Conv B (defOf k es) (defOf k ds)) : ∃ p, Has B p (keepsOf ks ds es) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Book.keeps»
  induction ks with
  | nil =>
    have p := pars_leaf (xs := [(Q1, Form.texts []), (Q2, ds), (Q2, es)]) cl hk
    rw [show leaf _ [] _ = Eql (foundOf es) (foundOf ds) (Ref "Bool") by
      leaf_is «serverVersion.Session_2f_Server_2f_spec_3a_Book.keeps»; exact ⟨rfl, rfl⟩] at p
    obtain ⟨u, p1, p2⟩ := cf
    exact ⟨Rfl, (pars_eq p1 p2).at (csym ⟨_, p, .refl⟩)⟩
  | cons k ks ih =>
    obtain ⟨r, hr⟩ := ih fun j hj => c j (by simp [hj])
    have p := pars_leaf (xs := [(Q1, Form.texts (k :: ks)), (Q2, ds), (Q2, es)]) cl hk
    rw [show leaf _ [] _ = sigmaOf (Lab "Q2") (Lab "Q2") (Eql (defOf k es) (defOf k ds) (App Q0 (App Q0 (Ref "Maybe") (Lab "Q2")) (Ref "Book_2f_impl_3a_Def")))
      (Lam Q0 (App Q2 (App Q2 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Book.keeps") (Form.texts ks)) (ren Nat.succ ds)) (ren Nat.succ es))) by
        leaf_is «serverVersion.Session_2f_Server_2f_spec_3a_Book.keeps»; rfl] at p
    obtain ⟨u, p1, p2⟩ := c k (by simp)
    have h1 : Has B Rfl (Eql (defOf k es) (defOf k ds) (App Q0 (App Q0 (Ref "Maybe") (Lab "Q2")) (Ref "Book_2f_impl_3a_Def"))) := pars_eq p1 p2
    refine ⟨_, (Has.sigma cl hE h1 (b := r) (hr.at (csym ⟨_, .step (.beta par_refl par_refl) ?_, .refl⟩))).at (csym ⟨_, p, .refl⟩)⟩
    simp only [Term.inst, Term.sub, one_ren, sub_texts]
    exact .refl

-- the proof that Requests.keep asks for: none of the requests edits is a halt, and Book.found and the defs with the names ks
-- are the same after each of them
theorem has_keep (cl : Book.Closed B) (hb : Contains B baseVersion) (hE : Contains B existsVersion) (hS : Contains B serverVersion)
    (nh : ∀ q ∈ edits, q.head? ≠ some 72)
    (cf : ∀ xs ys, edits = xs ++ ys → Conv B (foundOf (bookFrom xs ds)) (foundOf ds))
    (c : ∀ k ∈ ks, ∀ xs ys, edits = xs ++ ys → Conv B (defOf k (bookFrom xs ds)) (defOf k ds)) : ∃ p, Has B p (keepOf edits ks ds) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Requests.keep»
  induction edits generalizing ds with
  | nil =>
    have p := pars_leaf (xs := [(Q1, Form.texts []), (Q2, Form.texts ks), (Q2, ds)]) cl hk
    rw [show leaf _ [] _ = Ref "Unit" by leaf_is «serverVersion.Session_2f_Server_2f_spec_3a_Requests.keep»] at p
    exact ⟨_, (unit_has cl hb).at (csym ⟨_, p, .refl⟩)⟩
  | cons q edits ih =>
    have found_conv {x y} (c : Conv B x y) : Conv B (foundOf x) (foundOf y) := conv_app c
    have cf1 : Conv B (foundOf (cmdBook q ds)) (foundOf ds) :=
      conv_trans (csym (found_conv (conv_trans ⟨_, book_cons cl hS (qs := []), .refl⟩ ⟨_, book_nil cl hS, .refl⟩))) (cf [q] edits rfl)
    have get_conv {k x y} (c : Conv B x y) : Conv B (defOf k x) (defOf k y) := conv_app (conv_app c)
    have c1 {k} (hk : k ∈ ks) : Conv B (defOf k (cmdBook q ds)) (defOf k ds) :=
      conv_trans (csym (get_conv (conv_trans ⟨_, book_cons cl hS (qs := []), .refl⟩ ⟨_, book_nil cl hS, .refl⟩))) (c k hk [q] edits rfl)
    obtain ⟨r2, h2⟩ := has_keeps cl hE hS (ks := ks) cf1 fun k hk => c1 hk
    obtain ⟨r3, h3⟩ := ih (ds := cmdBook q ds) (fun x hx => nh x (by simp [hx]))
      (fun xs ys e => conv_trans (conv_trans (csym (found_conv ⟨_, book_cons cl hS, .refl⟩)) (cf (q :: xs) ys (by rw [e]; rfl))) (csym cf1))
      fun k hk xs ys e =>
        conv_trans (conv_trans (csym (get_conv ⟨_, book_cons cl hS, .refl⟩)) (c k hk (q :: xs) ys (by rw [e]; rfl))) (csym (c1 hk))
    have p := pars_leaf (xs := [(Q1, Form.texts (q :: edits)), (Q2, Form.texts ks), (Q2, ds)]) cl hk
    simp [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.keep», leaf, Turns.texts_cons, Quan.fld, Term.sub, Env.sub, Term.spine, Subst.up, Term.ren, ren_texts] at p
    have p2 := pars_trans p (.step (.unlet par_refl par_refl) .refl)
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_succ, one_ren, sub_texts, ren_texts, sub_bytes, ren_bytes] at p2
    have h1 : Has B Rfl (Eql (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Cmd.is__halt") (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes q)))
        (Tup Q1 (Lab "False") (Lab "()")) (Ref "Bool")) := pars_eq (is_halt cl hb hS (nh q (by simp))) .refl
    have h23 := Has.sigma (g0 := Lab "Q2") (g1 := Lab "Q2") (P := Lam Q0 (keepOf edits ks (cmdBook q (ren Nat.succ ds)))) cl hE h2
      (h3.at (csym ⟨_, .step (.beta par_refl par_refl) (by
        simp only [keepOf, cmdBook, Term.inst, Term.sub, one_ren, sub_texts, sub_bytes]; exact .refl), .refl⟩))
    refine ⟨_, (Has.sigma cl hE h1 (h23.at (csym ⟨_, .step (.beta par_refl par_refl) (by
      simp only [Term.inst, Term.sub, Subst.up, sub_succ, one_ren, sub_texts, sub_bytes]; exact .refl), .refl⟩))).at (csym ⟨_, p2, .refl⟩)⟩

-- the requests of the law, as a host sends them
theorem again_pars (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) :
    Pars B (againOf before edits) (Form.texts (before ++ [letter 'C'] :: (edits ++ [[letter 'C'], [letter 'W']]))) := by
  have hw := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Work»
  have work : Pars B (Ref "Session_2f_Server_2f_spec_3a_Work") (bytes [letter 'W']) := .step (.delta hw (cl _ _ hw))
    (pars_tup .refl (pars_tup (letter_pars (b := letter 'W') hB cl hb hS «baseVersion.U32.lit87» (by simp [baseVersion]) rfl letters.2.2.2.2.2 rfl rfl .refl) .refl))
  have two : Pars B (Tup Q1 (Lab "Con") (Tup Q1 (Ref "Session_2f_Server_2f_spec_3a_Compile") (Tup Q1 (Tup Q1 (Lab "Con")
      (Tup Q1 (Ref "Session_2f_Server_2f_spec_3a_Work") (Tup Q1 (Tup Q1 (Lab "Nil") (Lab "()")) (Lab "()")))) (Lab "()"))))
      (Form.texts [[letter 'C'], [letter 'W']]) :=
    pars_tup .refl (pars_tup (compile_pars hB cl hb hS) (pars_tup (pars_tup .refl (pars_tup work .refl)) .refl))
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Requests.again»)
    (u := appendOf (Form.texts before) (Tup Q1 (Lab "Con") (Tup Q1 (Ref "Session_2f_Server_2f_spec_3a_Compile")
      (Tup Q1 (appendOf (Form.texts edits) (Tup Q1 (Lab "Con") (Tup Q1 (Ref "Session_2f_Server_2f_spec_3a_Compile") (Tup Q1 (Tup Q1 (Lab "Con")
        (Tup Q1 (Ref "Session_2f_Server_2f_spec_3a_Work") (Tup Q1 (Tup Q1 (Lab "Nil") (Lab "()")) (Lab "()")))) (Lab "()"))))) (Lab "()")))))
    (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.again», appendOf]; walks)) ?_
  exact pars_trans (pars_app .refl (pars_tup .refl (pars_tup (compile_pars hB cl hb hS)
    (pars_tup (pars_trans (pars_app .refl two) (append_pars cl hb)) .refl))))
    (append_pars (xs := before) (ys := [letter 'C'] :: (edits ++ [[letter 'C'], [letter 'W']])) cl hb)

-- the law, for any terms t and n that are Nats
theorem work_law {t n : Term} (hc : Book.Sound B) (h : workLaw.missing B = []) (ht : Has B t (Ref "Nat")) (hn : Has B n (Ref "Nat"))
    (on : Pars B (haveHalt before) (Form.bool false)) (apart : Pars B (apartOf (bookAfter before) ks) (Form.bool true))
    (keep : Has B r (keepOf edits ks (bookAfter before))) :
    let X := lastOf (servesOf t n (againOf before edits))
    Has B X (Ref "Session_2f_Server_2f_spec_3a_Bytes") ∧ ∃ (ms : Term) (w : List UInt8), Runs B X (bytes w) ∧ Runs B (madeReply ms) (bytes w) ∧
      Runs B (newOf n ms ks (bookAfter before)) (Form.bool true) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [workLaw, m])
  have hE : Contains B existsVersion := fun d m => Law.holds h d (by simp [workLaw, m])
  have hI : Contains B incrementalVersion := fun d m => Law.holds h d (by simp [workLaw, m])
  have hS : Contains B serverVersion := fun d m => Law.holds h d (by simp [workLaw, m])
  have cl := hc.2.1
  have hN := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Names»
  have names : Has B (Form.texts ks) (Ref "Session_2f_Server_2f_spec_3a_Names") := (has_texts hT cl).at ⟨_, .refl, .step (.delta hN (cl _ _ hN)) .refl⟩
  have p := ((((((Law.proved hc h).app (own_has cl hI)).app hn).app ht).app (has_requests hT cl hS (qs := before))).app (pars_eq on .refl)).app names
    |>.app (pars_eq apart .refl) |>.app (has_requests hT cl hS (qs := edits)) |>.app keep
  obtain ⟨-, ms, -, -, p⟩ := p.exists_typed hc hE
  have p1 := p.1
  obtain ⟨tE, e0, -, he0, q⟩ := p.exists_typed hc hE
  have e1 : Proved B _ (Eql _ _ _) := ⟨p1, ⟨e0, he0⟩, tE⟩
  obtain ⟨hX, w, r1, r2⟩ := same_bytes hc hT hS e1 (X := lastOf (servesOf t n (againOf before edits))) (Z := madeReply ms)
  exact ⟨hX, ms, w, r1, r2, q.gives hc plain_bool⟩

-- the premise of the law on the edits, from one on the defs and Book.found
theorem keep_of (cl : Book.Closed B) (hb : Contains B baseVersion) (hE : Contains B existsVersion) (hS : Contains B serverVersion)
    (nh : ∀ q ∈ edits, q.head? ≠ some 72)
    (found : ∃ b, ∀ xs ys, edits = xs ++ ys → Runs B (foundOf (bookAfter (before ++ xs))) b)
    (keep : ∀ k ∈ ks, ∃ m, ∀ xs ys, edits = xs ++ ys → Runs B (defOf k (bookAfter (before ++ xs))) m) :
    ∃ r, Has B r (keepOf edits ks (bookAfter before)) := by
  refine has_keep cl hb hE hS nh (fun xs ys e => ?_) fun k hk xs ys e => ?_
  · obtain ⟨b, h⟩ := found
    have h0 := h [] edits rfl
    rw [List.append_nil] at h0
    have c : Conv B (foundOf (bookAfter (before ++ xs))) (foundOf (bookFrom xs (bookAfter before))) := conv_app (book_append cl hS)
    exact conv_trans (csym c) (conv_trans ⟨_, (h xs ys e).pars cl, .refl⟩ (csym ⟨_, h0.pars cl, .refl⟩))
  · obtain ⟨m, h⟩ := keep k hk
    have h0 := h [] edits rfl
    rw [List.append_nil] at h0
    have c : Conv B (defOf k (bookAfter (before ++ xs))) (defOf k (bookFrom xs (bookAfter before))) := conv_app (conv_app (book_append cl hS))
    exact conv_trans (csym c) (conv_trans ⟨_, (h xs ys e).pars cl, .refl⟩ (csym ⟨_, h0.pars cl, .refl⟩))

end Work

-- an untouched group is not optimized again. ks are names of a group of defs that, in the book that the requests before make,
-- use no other names. The host sends before, then C, then edits, then C again; none of its requests is a halt (H), and while
-- it sends edits, Book.found and the def of each name of ks stay the same. Then the reply to W tells the sides ms that the
-- last compile asked the optimizer for, and none of them is a side of a def of ks that the program had at the first C
sound theorem an_untouched_group_is_not_optimized_again {B : Book} {t n : Nat} (hc : Book.check B = .ok ()) (h : workLaw.missing B = [])
    (on : ∀ q ∈ before ++ edits, q.head? ≠ some (letter 'H'))
    (apart : Runs B (apartOf (bookAfter before) ks) (Form.bool true))
    (found : ∃ b, ∀ xs ys, edits = xs ++ ys → Runs B (Work.foundOf (bookAfter (before ++ xs))) b)
    (keep : ∀ k ∈ ks, ∃ m, ∀ xs ys, edits = xs ++ ys → Runs B (defOf k (bookAfter (before ++ xs))) m) :
    ∃ (ms : Term) (w : List UInt8), Runs B (lastOf (servesOf (Form.nat t) (Form.nat n) (againOf before edits))) (bytes w) ∧
      Runs B (madeReply ms) (bytes w) ∧ Runs B (newOf (Form.nat n) ms ks (bookAfter before)) (Form.bool true) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [workLaw, m])
  have hb : Contains B baseVersion := fun d m => Law.holds h d (by simp [workLaw, m])
  have hE : Contains B existsVersion := fun d m => Law.holds h d (by simp [workLaw, m])
  have hS : Contains B serverVersion := fun d m => Law.holds h d (by simp [workLaw, m])
  have cl := hc.2.1
  obtain ⟨r, hr⟩ := Work.keep_of cl hb hE hS (fun q hq => on q (by simp [hq])) found keep
  exact (Work.work_law hc h (has_nat hT cl) (has_nat hT cl) (no_halt cl hb hS fun q hq => on q (by simp [hq])) (apart.pars cl) hr).2
