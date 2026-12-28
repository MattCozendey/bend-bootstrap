import Book.Prune
import Joining.Generated.Gate
import Solver.Proved
import Solver.Whole.Program

-- Gate
-- ====
--
-- a_module_comes_from_a_good_part: the law of src/Front/Gate/spec.bend, in the terms of the kernel. The law says "well
-- typed" and "live" with the defs of our theory in Bend (Defs.Good), and the theorem with those of bendtt.lean.

open Quan Term

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

def gateLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ existsVersion ++ gateVersion, «gateVersion.Front_2f_Gate_2f_spec_3a_a__module__comes__from__a__good__part»⟩

namespace Gate

open Supersolver.Link Sound

-- The part that runs
-- ------------------

-- the defs of the law's own file that say what a part of a book is, where the defs of our theory in Bend have their own names
def ownNames : List (String × String) :=
  [("Names.has", "Theory_2f_impl_3a_Names.has"), ("Defs.keep.if", "Solver_2f_spec_3a_Defs.keep.if"), ("Bool", "Bool"), ("Word", "Word"),
   ("Front_2f_Gate_2f_spec_3a_Defs.miss", "Front_2f_Gate_2f_spec_3a_Defs.miss"),
   ("Front_2f_Gate_2f_spec_3a_Defs.without", "Front_2f_Gate_2f_spec_3a_Defs.without")]

def ownName (s : String) : String := ((ownNames.find? (·.2 == s)).map (·.1)).getD (impl s)

def termMiss : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Term.miss", lit% (Rename.term ownName «gateVersion.Front_2f_Gate_2f_spec_3a_Term.miss».T),
    lit% (Rename.term ownName «gateVersion.Front_2f_Gate_2f_spec_3a_Term.miss».v), false⟩
def defsMiss : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Defs.miss", lit% (Rename.term ownName «gateVersion.Front_2f_Gate_2f_spec_3a_Defs.miss».T),
    lit% (Rename.term ownName «gateVersion.Front_2f_Gate_2f_spec_3a_Defs.miss».v), false⟩
def defsWithout : Def :=
  ⟨"Front_2f_Gate_2f_spec_3a_Defs.without", lit% (Rename.term ownName «gateVersion.Front_2f_Gate_2f_spec_3a_Defs.without».T),
    lit% (Rename.term ownName «gateVersion.Front_2f_Gate_2f_spec_3a_Defs.without».v), false⟩
def partVersion : List Def := [termMiss, defsMiss, defsWithout]

-- the defs of ds whose names are not in js, in their order
def without (ds : List Def) (js : List String) : List Def := ds.filter fun d => !js.contains d.k

-- What is missing
-- ---------------

-- the names of the data of a book, of which Defs.Good speaks
def bookNames : List String :=
  ["Def", "Term.Var", "Term.Ref", "Term.Ann", "Term.Let", "Term.Typ", "Term.Min", "Term.All", "Term.Lam", "Term.App", "Term.Sig",
   "Term.Tup", "Term.Prj", "Term.Enu", "Term.Lab", "Term.Mat", "Term.Efq", "Term.Eql", "Term.Rfl", "Term.Rwt", "Quan.Q0", "Quan.Q1",
   "Quan.Q2", "Some", "Zero", "Succ", "List"] ++ fixed

-- what the theorem asks of a book, and that B lacks: the law with the defs that say what it means, and our theory in Bend, the
-- names of which are found as in missingWhole
def missing (B : Book) : List String :=
  let ps := namesIn B ours (ourKnown B)
  let (s1, s2) := (first ps, second ps)
  let σ (s : String) := other s2 (other s1 s)
  gateLaw.missing B ++ (need (swaps s1) "names of the theory" ++ (need (swaps s2) "names of the theory in main.bend's book" ++
  (need (bookNames.all fun k => σ k == impl k) "names of the data of a book" ++
  (need (σ "Defs.Good" == "Solver_2f_spec_3a_Defs.Good" && σ "Defs.Distinct" == "Solver_2f_Core_2f_laws_3a_Defs.Distinct") "Defs.Good" ++
  (need (ownNames.all fun p => σ p.1 == p.2) "names of the part of a book" ++
  lacks B s2 (((theoryVersion ++ partVersion).map (Rename.defn (other s1))).map (Rename.defn (other s2))))))))

-- What the theorem says
-- ---------------------

-- Gate.main(write, Con{77, files}): what the program with the front end write answers when it is asked for the module of files
def answerOf (write : Term) (files : List UInt8) : Term :=
  App Q1 (App Q1 (Ref "Front_2f_Gate_2f_impl_3a_Gate.main") write) (bytes (77 :: files))

-- the type of a front end: List<&2, Word(8n)> -> Written
def frontEnd : Term := All Q1 listBytes (Ref "Front_2f_Gate_2f_impl_3a_Written")

-- Written.book{ds}
def bookOfDefs (nm : Naming) (ds : List Def) : Term := ctor "Front_2f_Gate_2f_impl_3a_Written.book" [Rename.term impl (defsF nm ds)]

-- Book.read(p)
def readOf (p : List UInt8) : Term := App Q1 (Ref (impl "Book.read")) (bytes p)

-- Runs
-- ----

-- the String whose characters have these literals
def textOf : List String → Term
  | [] => ctor "SNil" []
  | c :: cs => ctor "SCon" [ctor "Chr" [Ref c], textOf cs]

section
variable {B : Book} (cl : Book.Closed B) (hb : Contains B baseVersion) (hG : Contains B gateVersion)
include cl hb hG

local macro "gv" d:term : term => `(hG $d (by simp [gateVersion]))

-- a def that a reduction may unfold
omit hb hG in
theorem held {tb : List Def} (h : ∀ d ∈ tb, Book.get B d.k = some d) : Holds B tb := fun d m => ⟨h d m, cl _ _ (h d m)⟩

omit hG in
private theorem begin_and {a b : Bool} (px : Pars B x (Form.bool a)) (py : Pars B y (Form.bool b)) :
    Pars B (App Q1 (App Q1 (Ref "Bool.and") x) y) (Form.bool (a && b)) := by
  refine pars_trans (pars_app (pars_app .refl px) py) ?_
  cases a <;> cases b <;>
    exact pars_call (xs := [(Q1, _), (Q1, _)]) cl (hb «baseVersion.Bool.and» (by simp [baseVersion]))
      (by simp [«baseVersion.Bool.and», walk, Form.bool, ctor, bindsAt, Quan.live, Quan.fld, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine])

-- Bytes.begin is what it says
theorem begin_pars : ∀ {ps bs : List UInt8},
    Pars B (App Q1 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Bytes.begin") (bytes ps)) (bytes bs)) (Form.bool (ps.isPrefixOf bs)) := by
  have hk := gv «gateVersion.Front_2f_Gate_2f_spec_3a_Bytes.begin»
  intro ps
  induction ps with
  | nil =>
    intro bs
    exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hk (by
      simp [«gateVersion.Front_2f_Gate_2f_spec_3a_Bytes.begin», walk, bytes, list, Form.bool, ctor, bindsAt, Quan.live, Quan.fld, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine])
  | cons a ps ih =>
    intro bs
    cases bs with
    | nil =>
      exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hk (by
        simp [«gateVersion.Front_2f_Gate_2f_spec_3a_Bytes.begin», walk, bytes, list, Form.bool, ctor, bindsAt, Quan.live, Quan.fld, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine])
    | cons b bs =>
      let u (b : UInt8) : Term := App Q1 (Ref "Shared_2f_shared_3a_Byte.to__u32") (byte b)
      refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl hk
        (u := App Q1 (App Q1 (Ref "Bool.and") (App Q1 (App Q1 (Ref "U32.is__eq") (u a)) (u b)))
          (App Q1 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Bytes.begin") (bytes ps)) (bytes bs))) (by
        simp [«gateVersion.Front_2f_Gate_2f_spec_3a_Bytes.begin», walk, bytes, list, ctor, bindsAt, Quan.live, Quan.fld, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine, u])) ?_
      have n {b : UInt8} : Pars B (u b) (Protocol.u32 b.toNat) :=
        Protocol.to_u32 cl hb (gv «gateVersion.Shared_2f_shared_3a_Word.pad») (gv «gateVersion.Shared_2f_shared_3a_Byte.to__u32»)
      have l (b : UInt8) : b.toNat < 2 ^ 32 := Nat.lt_trans b.toNat_lt (by decide)
      have := begin_and cl hb (Protocol.u32_is_eq cl hb n n (l a) (l b)) (ih (bs := bs))
      rwa [show (decide (a.toNat = b.toNat) && ps.isPrefixOf bs) = (a :: ps).isPrefixOf (b :: bs) by
        simp only [List.isPrefixOf, UInt8.toNat_inj]; rfl] at this


-- X.Bytes.of("Error: ") is its bytes
theorem error_pars : Pars B (App Q1 (Ref "Front_2f_Text_2f_impl_3a_Bytes.of") (textOf ["U32.lit69", "U32.lit114", "U32.lit114", "U32.lit111", "U32.lit114", "U32.lit58", "U32.lit32"]))
    (bytes (utf "Error: ")) := by
  have b (d : Def) (h : d ∈ baseVersion) := hb d h
  have H : Holds B [«gateVersion.Front_2f_Text_2f_impl_3a_Bytes.of», «gateVersion.Shared_2f_shared_3a_Byte.from__u32»,
      «gateVersion.Shared_2f_shared_3a_Word.low», «baseVersion.U32.lit69», «gateVersion.U32.lit114», «baseVersion.U32.lit111»,
      «baseVersion.U32.lit58», «gateVersion.U32.lit32»] := held cl (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨gv _, gv _, gv _, b _ (by simp [baseVersion]), gv _, b _ (by simp [baseVersion]), b _ (by simp [baseVersion]), gv _⟩)
  have p := nf_sound H (n := 100) (t := App Q1 (Ref "Front_2f_Text_2f_impl_3a_Bytes.of")
    (textOf ["U32.lit69", "U32.lit114", "U32.lit114", "U32.lit111", "U32.lit114", "U32.lit58", "U32.lit32"]))
  rwa [show nf _ 100 _ = bytes (utf "Error: ") from by decide +kernel] at p

-- Command.module(files) is the letter M, and files
theorem module_pars : Pars B (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Command.module") (bytes files)) (bytes (77 :: files)) := by
  have H : Holds B [«gateVersion.Shared_2f_shared_3a_Byte.from__u32», «gateVersion.Shared_2f_shared_3a_Word.low», «baseVersion.U32.lit77»] := held cl (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨gv _, gv _, hb _ (by simp [baseVersion])⟩)
  refine pars_trans (pars_call (xs := [(Q1, _)]) cl (gv «gateVersion.Front_2f_Gate_2f_spec_3a_Command.module»)
    (u := ctor "Con" [App Q1 (Ref "Shared_2f_shared_3a_Byte.from__u32") (Ref "U32.lit77"), bytes files]) (by
      simp [«gateVersion.Front_2f_Gate_2f_spec_3a_Command.module», walk, ctor, bindsAt, Quan.live, Quan.fld, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine])) ?_
  refine pars_tup .refl (pars_tup ?_ .refl)
  rw [show byte 77 = nf [«gateVersion.Shared_2f_shared_3a_Byte.from__u32», «gateVersion.Shared_2f_shared_3a_Word.low», «baseVersion.U32.lit77»] 100
    (App Q1 (Ref "Shared_2f_shared_3a_Byte.from__u32") (Ref "U32.lit77")) from by decide +kernel]
  exact nf_sound H

-- the name of a program's main
theorem main_pars : Pars B (Ref "Program_2f_impl_3a_Program.name.main") (bytes (utf "main")) := by
  have H : Holds B [«gateVersion.Program_2f_impl_3a_Program.name.main», «gateVersion.Shared_2f_shared_3a_Byte.from__u32», «gateVersion.Shared_2f_shared_3a_Word.low»,
      «baseVersion.U32.lit109», «baseVersion.U32.lit97», «gateVersion.U32.lit105», «baseVersion.U32.lit110»] := held cl (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨gv _, gv _, gv _, hb _ (by simp [baseVersion]), hb _ (by simp [baseVersion]), gv _, hb _ (by simp [baseVersion])⟩)
  have p := nf_sound H (n := 100) (t := Ref "Program_2f_impl_3a_Program.name.main")
  rwa [show nf _ 100 _ = bytes (utf "main") from by decide +kernel] at p

-- ds without js is a list of defs
omit hb cl in
theorem without_has (hd : Has B d bookOf) (hj : Has B j (listOf listBytes)) :
    Has B (App Q2 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Defs.without") d) j) bookOf := by
  have h := Has.ref (gv «gateVersion.Front_2f_Gate_2f_spec_3a_Defs.without»)
  refine ⟨fun s => ?_, live_app.2 ⟨live_app.2 ⟨h.live, fun _ => hd.live⟩, fun _ => hj.live⟩, ?_⟩
  · simp only [Term.sub]; rw [hd.closed s, hj.closed s]
  · exact Typed.app (Typed.app h.typed hd.typed) hj.typed

end

-- Names
-- -----

section
variable {σ τ : String → String} (h : ∀ k ∈ bookNames, σ k = τ k)
include h

local macro "lb" : tactic => `(tactic| (simp only [Rename.term]; try rw [h _ (by simp [bookNames, fixed])]))

theorem same_ctor {fs : List Term} (hk : k ∈ bookNames) (hf : ∀ f ∈ fs, Rename.term σ f = Rename.term τ f) :
    Rename.term σ (ctor k fs) = Rename.term τ (ctor k fs) := by
  have u := h "()" (by simp [bookNames, fixed])
  simp only [ctor, Rename.term, h k hk, Term.Tup.injEq, true_and]
  induction fs with
  | nil => simp only [List.foldr, Rename.term, u]
  | cons f fs ih =>
    simp only [List.foldr, Rename.term, hf f (.head _), ih fun g hg => hf g (.tail _ hg)]

theorem same_list {xs : List Term} (hx : ∀ x ∈ xs, Rename.term σ x = Rename.term τ x) : Rename.term σ (list xs) = Rename.term τ (list xs) := by
  induction xs with
  | nil => exact same_ctor h (by simp [bookNames, fixed]) nofun
  | cons x xs ih =>
    exact same_ctor h (by simp [bookNames, fixed]) (by simp [hx x (.head _), ih fun y hy => hx y (.tail _ hy)])

theorem same_bytes : Rename.term σ (bytes bs) = Rename.term τ (bytes bs) := by
  have bit {n v} : Rename.term σ (bits n v) = Rename.term τ (bits n v) := by
    induction n generalizing v with
    | zero => exact same_ctor h (by simp [bookNames, fixed]) nofun
    | succ n ih =>
      refine same_ctor h (by simp [bookNames, fixed]) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by split <;> exact same_ctor h (by simp [bookNames, fixed]) nofun, ih⟩
  refine same_list h fun x hx => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  exact bit

theorem same_nat : Rename.term σ (Form.nat n) = Rename.term τ (Form.nat n) := by
  induction n with
  | zero => exact same_ctor h (by simp [bookNames, fixed]) nofun
  | succ n ih => exact same_ctor h (by simp [bookNames, fixed]) (by simpa using ih)

theorem same_quan {q : Quan} : Rename.term σ (Form.quan q) = Rename.term τ (Form.quan q) := by
  cases q <;> exact same_ctor h (by simp [bookNames, fixed]) nofun

theorem same_term (nm : Naming) {t : Term} : Rename.term σ (termF nm t) = Rename.term τ (termF nm t) := by
  have b {k : String} : Rename.term σ (nameF nm k) = Rename.term τ (nameF nm k) := same_bytes h
  have bs {ks : List String} : Rename.term σ (namesF nm ks) = Rename.term τ (namesF nm ks) := same_list h fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact b
  induction t <;> exact same_ctor h (by simp [bookNames, fixed]) (by simp [*, same_nat h, same_quan h])

theorem same_defs (nm : Naming) {ds : List Def} : Rename.term σ (defsF nm ds) = Rename.term τ (defsF nm ds) := same_list h fun x hx => by
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
  refine same_ctor h (by simp [bookNames, fixed]) ?_
  have o : Rename.term σ (Form.bool d.o) = Rename.term τ (Form.bool d.o) := by cases d.o <;> exact same_ctor h (by simp [bookNames, fixed]) nofun
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨same_bytes h, same_term h nm, same_term h nm, o⟩
end

theorem term_two {σ τ : String → String} : ∀ {t : Term}, Rename.term σ (Rename.term τ t) = Rename.term (fun s => σ (τ s)) t := by
  intro t; induction t <;> simp [Rename.term, *]

theorem term_id {σ : String → String} (h : ∀ s, σ s = s) : ∀ {t : Term}, Rename.term σ t = t := by
  have : σ = id := funext h
  subst this; intro t; induction t <;> simp [Rename.term, *]

theorem plain_named {σ : String → String} (h : Plain t) : Plain (Rename.term σ t) := by
  induction h with
  | lab => exact .lab
  | rfl => exact .rfl
  | tup _ _ _ a b => exact .tup ‹_› a b

-- The part that runs, as it is computed
-- -------------------------------------

section
variable {B : Book} [Code B] (hp : Contains B partVersion) (nm : Naming) {js : List String}
include hp

theorem part_held {d : Def} (m : d ∈ partVersion) : Holds B [d] := by
  intro e he
  cases List.mem_singleton.1 he
  exact ⟨hp d m, (Code.lv (B := B)).1 _ _ (hp d m)⟩

abbrev missT (t j : Term) : Term := App Q2 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Term.miss") t) j
abbrev missD (t j : Term) : Term := App Q2 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Defs.miss") t) j
abbrev withoutT (t j : Term) : Term := App Q2 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Defs.without") t) j
abbrev andT (a b : Term) : Term := App Q1 (App Q1 (Ref "Bool.and") a) b

-- the call at a constructor, whose fields are l, is u
theorem miss_at {t u : Term} (l : List (Qt B)) (h : nf [termMiss] 100 (missT t (Var 0)) = u) : den l (missT t (Var 0)) = den l u :=
  den_red (part_held hp (by simp [partVersion])) h l

omit hp in
theorem two {a b : Term} {p q : Bool} (ha : mk B a = mk B (Form.bool p)) (hb : mk B b = mk B (Form.bool q)) :
    mk B (andT a b) = mk B (Form.bool (p && q)) := by
  have : mk B (andT a b) = ⟪"Bool.and" Q1 (mk B a) Q1 (mk B b)⟫ := rfl
  rw [this, ha, hb, and_q]

-- whether t names none of js
abbrev misses (js : List String) (t : Term) : Bool := t.refsIn fun k => !js.contains k

theorem term_miss_q {t : Term} : mk B (missT (termF nm t) (namesF nm js)) = mk B (Form.bool (misses js t)) := by
  let J := mk B (namesF nm js)
  have three {a b c : Term} {p q r : Bool} (ha : mk B a = mk B (Form.bool p)) (hb : mk B b = mk B (Form.bool q)) (hc : mk B c = mk B (Form.bool r)) :
      mk B (andT a (andT b c)) = mk B (Form.bool (p && (q && r))) := two ha (two hb hc)
  induction t with
  | Ref k =>
    refine (miss_at hp [J, mk B (nameF nm k)] (t := ctor "Term.Ref" [Var 1])
      (u := App Q1 (Ref "Bool.not") (App Q2 (App Q1 (Ref "Names.has") (Var 0)) (Var 1))) (by rfl)).trans ?_
    have := names_has_q (B := B) nm (ks := js) (k := k)
    refine (congrArg (qApp Q1 (mk B (Ref "Bool.not"))) this).trans ?_
    refine (not_q (a := decide (k ∈ js))).trans ?_
    simp [misses, Term.refsIn, Bool.and_assoc]
  | Ann a b ha hb | Min a b ha hb =>
    exact (miss_at hp [J, mk B (termF nm a), mk B (termF nm b)] (t := ctor _ [Var 1, Var 2])
      (u := andT (missT (Var 1) (Var 0)) (missT (Var 2) (Var 0))) (by rfl)).trans ((two ha hb).trans (by simp [misses, Term.refsIn, Bool.and_assoc]))
  | Let q a b ha hb | All q a b ha hb | App q a b ha hb | Sig q a b ha hb | Tup q a b ha hb =>
    exact (miss_at hp [J, mk B (termF nm a), mk B (termF nm b), mk B (Form.quan q)] (t := ctor _ [Var 3, Var 1, Var 2])
      (u := andT (missT (Var 1) (Var 0)) (missT (Var 2) (Var 0))) (by rfl)).trans ((two ha hb).trans (by simp [misses, Term.refsIn, Bool.and_assoc]))
  | Mat k a b ha hb =>
    exact (miss_at hp [J, mk B (termF nm a), mk B (termF nm b), mk B (nameF nm k)] (t := ctor _ [Var 3, Var 1, Var 2])
      (u := andT (missT (Var 1) (Var 0)) (missT (Var 2) (Var 0))) (by rfl)).trans ((two ha hb).trans (by simp [misses, Term.refsIn, Bool.and_assoc]))
  | Eql a b c ha hb hc | Rwt a b c ha hb hc =>
    exact (miss_at hp [J, mk B (termF nm a), mk B (termF nm b), mk B (termF nm c)] (t := ctor _ [Var 1, Var 2, Var 3])
      (u := andT (missT (Var 1) (Var 0)) (andT (missT (Var 2) (Var 0)) (missT (Var 3) (Var 0)))) (by rfl)).trans
      ((three ha hb hc).trans (by simp [misses, Term.refsIn, Bool.and_assoc]))
  | Typ a ha | Prj a ha =>
    exact (miss_at hp [J, mk B (termF nm a)] (t := ctor _ [Var 1]) (u := missT (Var 1) (Var 0)) (by rfl)).trans (ha.trans (by simp [misses, Term.refsIn, Bool.and_assoc]))
  | Lam q a ha =>
    exact (miss_at hp [J, mk B (termF nm a), mk B (Form.quan q)] (t := ctor _ [Var 2, Var 1]) (u := missT (Var 1) (Var 0)) (by rfl)).trans
      (ha.trans (by simp [misses, Term.refsIn, Bool.and_assoc]))
  | Var i => exact miss_at hp [J, mk B (Form.nat i)] (t := ctor _ [Var 1]) (u := Form.bool true) (by rfl)
  | Enu ks => exact miss_at hp [J, mk B (namesF nm ks)] (t := ctor _ [Var 1]) (u := Form.bool true) (by rfl)
  | Lab k => exact miss_at hp [J, mk B (nameF nm k)] (t := ctor _ [Var 1]) (u := Form.bool true) (by rfl)
  | Efq | Rfl => exact miss_at hp [J] (t := ctor _ []) (u := Form.bool true) (by rfl)

theorem defs_miss_q {ds : List Def} : mk B (missD (defsF nm ds) (namesF nm js)) = mk B (Form.bool (ds.all fun d => misses js d.T && misses js d.v)) := by
  have hd := part_held hp (d := defsMiss) (by simp [partVersion])
  induction ds with
  | nil => exact den_red hd (n := 100) (a := missD (ctor "Nil" []) (Var 0)) (b := Form.bool true) (by rfl) [mk B (namesF nm js)]
  | cons d ds ih =>
    refine (den_red hd (n := 100) (a := missD (ctor "Con" [ctor "Def" [Var 1, Var 2, Var 3, Var 4], Var 5]) (Var 0))
      (b := andT (andT (missT (Var 2) (Var 0)) (missT (Var 3) (Var 0))) (missD (Var 5) (Var 0))) (by rfl)
      [mk B (namesF nm js), mk B (nameF nm d.k), mk B (termF nm d.T), mk B (termF nm d.v), mk B (Form.bool d.o), mk B (defsF nm ds)]).trans ?_
    exact two (two (term_miss_q hp nm) (term_miss_q hp nm)) ih

theorem without_q {ds : List Def} : mk B (withoutT (defsF nm ds) (namesF nm js)) = mk B (defsF nm (without ds js)) := by
  have hd := part_held hp (d := defsWithout) (by simp [partVersion])
  induction ds with
  | nil => exact den_red hd (n := 100) (a := withoutT (ctor "Nil" []) (Var 0)) (b := ctor "Nil" []) (by rfl) [mk B (namesF nm js)]
  | cons d ds ih =>
    refine (den_red hd (n := 100) (a := withoutT (ctor "Con" [ctor "Def" [Var 1, Var 2, Var 3, Var 4], Var 5]) (Var 0))
      (b := App Q1 (App Q1 (App Q1 (Ref "Defs.keep.if") (App Q1 (Ref "Bool.not") (App Q2 (App Q1 (Ref "Names.has") (Var 0)) (Var 1))))
        (ctor "Def" [Var 1, Var 2, Var 3, Var 4])) (withoutT (Var 5) (Var 0))) (by rfl)
      [mk B (namesF nm js), mk B (nameF nm d.k), mk B (termF nm d.T), mk B (termF nm d.v), mk B (Form.bool d.o), mk B (defsF nm ds)]).trans ?_
    have e : qApp Q1 (mk B (Ref "Bool.not")) ⟪"Names.has" Q1 (mk B (namesF nm js)) Q2 (mk B (nameF nm d.k))⟫ = mk B (Form.bool !(decide (d.k ∈ js))) := by
      rw [names_has_q]; exact not_q
    refine (show ⟪"Defs.keep.if" Q1 (qApp Q1 (mk B (Ref "Bool.not")) ⟪"Names.has" Q1 (mk B (namesF nm js)) Q2 (mk B (nameF nm d.k))⟫)
      Q1 (mk B (defF nm d)) Q1 (mk B (withoutT (defsF nm ds) (namesF nm js)))⟫ = _ from ?_)
    rw [e, ih, keep_if_q]
    by_cases h : d.k ∈ js <;> simp [without, h] <;> rfl

end

theorem law {B : Book} {body : Term} {files m : List UInt8} (hc : Book.Sound B) (h : missing B = [])
    (hw : Has B (Lam Q1 body) frontEnd) (run : Runs B (answerOf (Lam Q1 body) files) (bytes m))
    (no : ¬ utf "Error: " <+: m) :
    ∃ p, Runs B (compileOf p) (bytes m) ∧ ∀ nm, Quans nm → ∃ ds, Runs B (App Q1 (Lam Q1 body) (bytes files)) (bookOfDefs nm ds) ∧
      ∃ js, ((without ds js).map (·.k)).Nodup ∧ Book.WellTyped (Book.of (without ds js)) ∧ Book.Live (Book.of (without ds js)) ∧
        Runs B (readOf p) (Rename.term impl (Form.some (defsF nm (without ds js)))) ∧
          (∀ d ∈ without ds js, misses js d.T ∧ misses js d.v) ∧ ∀ k ∈ js, nm.to k ≠ utf "main" := by
  simp only [Gate.missing, List.append_eq_nil_iff] at h
  generalize hps : namesIn B ours (ourKnown B) = ps at h
  obtain ⟨hl, m1, m2, m3, m4, m6, m5⟩ := h
  have m1 := need_nil m1
  have m2 := need_nil m2
  have m3 := need_nil m3
  have m4 := need_nil m4
  have m6 := need_nil m6
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at m3 m4 m6
  have hT : Contains B baseTypes := fun d m => Law.holds hl d (by simp [gateLaw, m])
  have hb : Contains B baseVersion := fun d m => Law.holds hl d (by simp [gateLaw, m])
  have hS : Contains B existsVersion := fun d m => Law.holds hl d (by simp [gateLaw, m])
  have hG : Contains B gateVersion := fun d m => Law.holds hl d (by simp [gateLaw, m])
  have hP := hb «baseVersion.Pair» (by simp [baseVersion])
  have cl := hc.2.1
  have cw : ∀ r, Term.ren r (Lam Q1 body) = Lam Q1 body := fun _ => closed_ren hw.closed
  -- the law, at these values
  have p := (((Law.proved hc hl).app hw).app (has_bytes hT cl (p := files))).app (has_bytes hT cl (p := m))
  have e1 : Pars B (App Q1 (App Q1 (Ref "Front_2f_Gate_2f_impl_3a_Gate.main") (Lam Q1 (App Q1 (Term.ren Nat.succ (Lam Q1 body)) (Var 0))))
      (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Command.module") (bytes files))) (Gate.answerOf (Lam Q1 body) files) := by
    refine pars_app (pars_app .refl ?_) (module_pars cl hb hG)
    have : Pars B (App Q1 (Term.ren Nat.succ (Lam Q1 body)) (Var 0)) body := by
      refine .step (.beta par_refl par_refl) ?_
      rw [Term.inst, sub_ren]
      have : Subst.one (Var 0) ∘ Ren.up Nat.succ = Var := by funext i; cases i <;> rfl
      rw [this, sub_var]; exact .refl
    exact pars_map (Lam Q1) (fun p => .lam p (.inl rfl)) this
  have p := p.app (a := Rfl) (pars_eq (pars_trans e1 (run.pars cl)) .refl)
  have p := p.app (a := Rfl) (pars_eq (v := Form.bool false) (by
    have := pars_trans (pars_app (pars_app .refl (error_pars cl hb hG)) .refl) (begin_pars cl hb hG (ps := utf "Error: ") (bs := m))
    rwa [show (utf "Error: ").isPrefixOf m = false by rw [Bool.eq_false_iff]; exact fun e => no (List.isPrefixOf_iff_prefix.1 e)] at this) .refl)
  -- what it gives
  obtain ⟨_, vp, hp, p⟩ := p.exists hc hS
  obtain ⟨p', rfl⟩ := canon_bytes hc.1 hT cl vp hp.typed
  obtain ⟨d, vd, hd, p⟩ := p.exists hc hS
  obtain ⟨j, vj, hj, p⟩ := p.exists hc hS
  have ⟨wrote, p⟩ := p.pair hc hS hP
  have ⟨good, p⟩ := p.pair hc hS hP
  have ⟨once, p⟩ := p.pair hc hS hP
  have ⟨miss, p⟩ := p.pair hc hS hP
  have ⟨stays, p⟩ := p.pair hc hS hP
  have ⟨reads, gives⟩ := p.pair hc hS hP
  refine ⟨p', (gives.eq hc plain_bytes).1 (.refl value_bytes), fun nm _ => ?_⟩
  -- the same in the book C, which has the names of our theory
  let C1 := Rename.book (other (second ps)) B
  let C := Rename.book (other (first ps)) C1
  have parts : Contains C (theoryVersion ++ partVersion) :=
    Rename.contains_book (swaps_ok m1) (Rename.contains_book (swaps_ok m2) (lacks_nil m5))
  have hp : Contains C partVersion := fun d m => parts d (List.mem_append_right _ m)
  haveI : Code C := {
    wt := Rename.typed_book (swaps_ok m1) (Rename.typed_book (swaps_ok m2) hc.1)
    lv := Rename.live_book (swaps_ok m1) (Rename.live_book (swaps_ok m2) hc.2)
    has := fun d m => parts d (List.mem_append_left _ m) }
  let τ (s : String) := other (first ps) (other (second ps) s)
  let σ (s : String) := other (second ps) (other (first ps) s)
  have back {s} : τ (σ s) = s := by simp only [τ, σ]; rw [(swaps_ok m2).inv, (swaps_ok m1).inv]
  have back' {s} : σ (τ s) = s := by simp only [τ, σ]; rw [(swaps_ok m1).inv, (swaps_ok m2).inv]
  have has {t T} (h : Has B t T) : Has C (Rename.term τ t) (Rename.term τ T) := by
    have := Rename.has_term (swaps_ok m1) (Rename.has_term (swaps_ok m2) h)
    rwa [term_two, term_two] at this
  have t1 {k j} (hk : k ∈ bookNames) (e : impl k = j) : τ j = k := by rw [← e, ← m3 k hk]; exact back
  have kept {k} (hk : k ∈ bookNames) (e : impl k = k) : τ k = k := t1 hk e
  have q2 : τ "Q2" = "Q2" := kept (by simp [bookNames, fixed]) (by decide +kernel)
  have li : τ "List" = "List" := kept (by simp [bookNames]) (by decide +kernel)
  have de : τ "Book_2f_impl_3a_Def" = "Def" := t1 (by simp [bookNames]) (by decide +kernel)
  have z1 : τ "Zero" = "Zero" := kept (by simp [bookNames]) (by decide +kernel)
  have z2 : τ "()" = "()" := kept (by simp [bookNames, fixed]) (by decide +kernel)
  have su : τ "Succ" = "Succ" := kept (by simp [bookNames]) (by decide +kernel)
  have g1 : τ "Solver_2f_spec_3a_Defs.Good" = "Defs.Good" := by rw [← m4.1]; exact back
  have g2 : τ "Solver_2f_Core_2f_laws_3a_Defs.Distinct" = "Defs.Distinct" := by rw [← m4.2]; exact back
  have own {k j} (h : (k, j) ∈ ownNames) : τ j = k := by
    have e : σ k = j := m6 _ h
    rw [← e]; exact back
  have o1 : τ "Theory_2f_impl_3a_Names.has" = "Names.has" := own (by simp [ownNames])
  have o2 : τ "Bool" = "Bool" := own (by simp [ownNames])
  have o3 : τ "Front_2f_Gate_2f_spec_3a_Defs.miss" = "Front_2f_Gate_2f_spec_3a_Defs.miss" := own (by simp [ownNames])
  have o4 : τ "Front_2f_Gate_2f_spec_3a_Defs.without" = "Front_2f_Gate_2f_spec_3a_Defs.without" := own (by simp [ownNames])
  have o5 : τ "True" = "True" := kept (by simp [bookNames, fixed]) (by decide +kernel)
  have o6 : τ "False" = "False" := kept (by simp [bookNames, fixed]) (by decide +kernel)
  have wo : τ "Word" = "Word" := own (by simp [ownNames])
  have hD : Val (Rename.term τ d) (mk C defsT) := by
    have t : Has C (Rename.term τ d) (Rename.term τ bookOf) := has hd
    rw [show Rename.term τ bookOf = defsT by simp only [bookOf, listOf, Rename.term, li, de, q2]] at t
    have v := Rename.value_term (swaps_ok m1) (Rename.value_term (swaps_ok m2) vd)
    rw [term_two] at v
    exact ⟨v, t.closed, t.live, _, t.typed, rfl⟩
  obtain ⟨ds, eD⟩ := (val_defs (l := []) nm).1 hD
  have ed : d = Rename.term impl (defsF nm ds) := by
    rw [← same_defs m3 nm, ← eD, term_two]
    exact (term_id fun s => back').symm
  have wrote : Runs B (App Q1 (Lam Q1 body) (bytes files)) (bookOfDefs nm ds) := by
    rw [bookOfDefs, ← ed]; exact wrote.gives hc (plain_ctor (by simpa [ed] using plain_named (plain_defs nm)))
  -- the names that are left out
  have by1 {bs} : Rename.term τ (bytes bs) = bytes bs := term_bytes fun s hs => by
    simp only [τ]; rw [swaps_fixed m2 s hs, swaps_fixed m1 s hs]
  have hJ : Val (Rename.term τ j) (mk C namesT) := by
    have t : Has C (Rename.term τ j) (Rename.term τ (listOf listBytes)) := has hj
    rw [show Rename.term τ (listOf listBytes) = namesT by
      simp only [listOf, listBytes, word8, Form.nat, ctor, List.foldr, Rename.term, li, q2, wo, z1, z2, su]] at t
    have v := Rename.value_term (swaps_ok m1) (Rename.value_term (swaps_ok m2) vj)
    rw [term_two] at v
    exact ⟨v, t.closed, t.live, _, t.typed, rfl⟩
  obtain ⟨js, eJ⟩ := (val_names (l := []) nm).1 hJ
  have hC : Book.Sound C := ⟨Code.wt, Code.lv⟩
  -- the defs that stay: the solver checks them, and the compiler gets them
  let part := App Q2 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Defs.without") d) j
  have hB : Has B part bookOf := without_has hG hd hj
  have eP : Rename.term τ part = withoutT (defsF nm ds) (namesF nm js) := by
    simp only [part, Rename.term, eD, eJ, o4]
  obtain ⟨-, ⟨g, hg⟩, -⟩ := good
  obtain ⟨-, ⟨o, ho⟩, -⟩ := once
  have hg : Has B g (App Q1 (App Q1 (App Q1 (Ref "Solver_2f_spec_3a_Defs.Good") part) (Form.nat 0)) part) := hg
  have ho : Has B o (App Q1 (Ref "Solver_2f_Core_2f_laws_3a_Defs.Distinct") part) := ho
  have hg := has hg
  have ho := has ho
  have zero : Rename.term τ (Form.nat 0) = Form.nat 0 := by simp only [Form.nat, ctor, List.foldr, Rename.term, z1, z2]
  simp only [Rename.term, g1, g2, zero] at hg ho
  rw [eP] at hg ho
  obtain ⟨v, hg⟩ := Has.val hg
  obtain ⟨w, ho⟩ := Has.val ho
  have hg : Val v ⟪"Defs.Good" Q1 (mk C (defsF nm (without ds js))) Q1 (mk C (Form.nat 0)) Q1 (mk C (defsF nm (without ds js)))⟫ := by
    rw [← without_q hp nm]; exact hg
  have ho : Val w ⟪"Defs.Distinct" Q1 (mk C (defsF nm (without ds js)))⟫ := by
    rw [← without_q hp nm]; exact ho
  have gb := good_book fun n d e => by have := defs_good_of nm (i := 0) hg n d e; rwa [Nat.zero_add] at this
  refine ⟨ds, wrote, js, distinct_names nm ho, gb.1, gb.2, ?_⟩
  have rC : Runs C (Rename.term τ part) (defsF nm (without ds js)) := by
    refine Has.runs hC (has hB) (plain_defs nm) ?_
    rw [eP]; exact mk_eq.1 (without_q hp nm)
  have cP : Conv B part (Rename.term impl (defsF nm (without ds js))) := by
    have r := (Rename.runs_iff' (swaps_ok m2)).1 ((Rename.runs_iff' (swaps_ok m1)).1 rC)
    rw [term_two, term_two, term_two, term_id fun s => back', ← same_defs m3 nm, ← term_two] at *
    exact ⟨_, r.pars cl, .refl⟩
  refine ⟨?_, ?_, ?_⟩
  · have hr : Has B (App Q1 (Ref "Book_2f_impl_3a_Book.read") (bytes p')) _ := reads.first
    rw [readOf, show impl "Book.read" = "Book_2f_impl_3a_Book.read" by decide +kernel]
    refine hr.runs hc (plain_named (plain_ctor (by simpa using plain_defs nm))) (conv_trans (reads.conv hc) ?_)
    simp only [Form.some, ctor, List.foldr, Rename.term, show impl "Some" = "Some" by decide +kernel, show impl "()" = "()" by decide +kernel]
    obtain ⟨u, a, b⟩ := cP
    exact ⟨_, pars_tup .refl (pars_tup a .refl), pars_tup .refl (pars_tup b .refl)⟩
  · obtain ⟨-, ⟨g, hg⟩, -⟩ := miss
    have hg : Has B g (Eql (App Q2 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Defs.miss") part) j) (Form.bool true) (Ref "Bool")) := hg
    have hg := has hg
    have e : mk C (Rename.term τ (App Q2 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Defs.miss") part) j)) = mk C (Rename.term τ (Form.bool true)) :=
      mk_eq.2 (hC.adequate hg.closed hg.live hg.typed crefl)
    have a : mk C (Rename.term τ (App Q2 (App Q1 (Ref "Front_2f_Gate_2f_spec_3a_Defs.miss") part) j)) =
        qApp Q2 (qApp Q1 (mk C (Ref "Front_2f_Gate_2f_spec_3a_Defs.miss")) (mk C (withoutT (defsF nm ds) (namesF nm js)))) (mk C (namesF nm js)) := by
      rw [← eP, ← eJ, ← o3]; simp only [Rename.term, o3]; rfl
    have b : Rename.term τ (Form.bool true) = Form.bool true := by simp only [Form.bool, ctor, List.foldr, Rename.term, ite_true, o5, z2]
    rw [a, without_q hp nm, b] at e
    have e := bool_inj' (plain_eq Sound.plain_bool Sound.plain_bool ((defs_miss_q hp nm).symm.trans e))
    intro x hx
    simpa using List.all_eq_true.1 e x hx
  · obtain ⟨-, ⟨g, hg⟩, -⟩ := stays
    have hg : Has B g (Eql (App Q2 (App Q1 (Ref "Theory_2f_impl_3a_Names.has") j) (Ref "Program_2f_impl_3a_Program.name.main")) (Form.bool false) (Ref "Bool")) := hg
    have hg : Has B g (Eql (App Q2 (App Q1 (Ref "Theory_2f_impl_3a_Names.has") j) (bytes (utf "main"))) (Form.bool false) (Ref "Bool")) :=
      hg.at ⟨_, pars_map (fun t => Eql (App Q2 _ t) _ _) (fun p => .eql (.app par_refl p) par_refl par_refl) (main_pars cl hb hG), .refl⟩
    have hg := has hg
    have e : mk C (Rename.term τ (App Q2 (App Q1 (Ref "Theory_2f_impl_3a_Names.has") j) (bytes (utf "main")))) = mk C (Rename.term τ (Form.bool false)) :=
      mk_eq.2 (hC.adequate hg.closed hg.live hg.typed crefl)
    have a : Rename.term τ (App Q2 (App Q1 (Ref "Theory_2f_impl_3a_Names.has") j) (bytes (utf "main"))) =
        App Q2 (App Q1 (Ref "Names.has") (namesF nm js)) (nameF nm (nm.of (utf "main"))) := by
      simp only [Rename.term, o1, eJ, by1, nameF, nm.to_of]
    have b : Rename.term τ (Form.bool false) = Form.bool false := by
      simp only [Form.bool, ctor, List.foldr, Rename.term, Bool.false_eq_true, ite_false, o6, z2]
    rw [a, b] at e
    have e := bool_inj' (plain_eq Sound.plain_bool Sound.plain_bool ((names_has_q nm).symm.trans e))
    intro k hk h
    rw [← h, nm.of_to] at e
    exact absurd hk (of_decide_eq_false e)

end Gate

-- a module comes from a good part: write is a front end, and the program with it answers m when it is asked for the module of
-- files. If m is no error, then write gives the defs ds of a book for these files, and the part of ds without the defs js has
-- names that are each there once, and is well typed and live in the kernel's theory as a book of its own. And m is what our
-- compiler gives for the bytes p, which read as that part. No def of the part names one of js, in its type or its body, and main
-- is none of them. The names of ds are Strings, and those of the book are bytes: nm says which is which, and it can be any map,
-- one to one, that keeps the quantities
sound theorem a_module_comes_from_a_good_part (hc : Book.check B = .ok ()) (h : Gate.missing B = [])
    (hw : Has B (Lam Q1 body) Gate.frontEnd) (run : Runs B (Gate.answerOf (Lam Q1 body) files) (bytes m))
    (no : ¬ Sound.utf "Error: " <+: m) :
    ∃ p, Runs B (compileOf p) (bytes m) ∧ ∀ nm, Sound.Quans nm → ∃ ds, Runs B (App Q1 (Lam Q1 body) (bytes files)) (Gate.bookOfDefs nm ds) ∧
      ∃ js, ((Gate.without ds js).map (·.k)).Nodup ∧ Book.WellTyped (Book.of (Gate.without ds js)) ∧ Book.Live (Book.of (Gate.without ds js)) ∧
        Runs B (Gate.readOf p) (Rename.term impl (Form.some (Sound.defsF nm (Gate.without ds js)))) ∧
          (∀ d ∈ Gate.without ds js, Gate.misses js d.T ∧ Gate.misses js d.v) ∧ ∀ k ∈ js, nm.to k ≠ Sound.utf "main" :=
  Gate.law hc h hw run no
