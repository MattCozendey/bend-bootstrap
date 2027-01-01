import Solver.Whole.Reply
import Solver.Compact
import Book.Go

-- Unpack
-- ======
--
-- What Unpack.read of src/Solver/Program/compact.bend gives for compact bytes that unpack (src/Solver/Compact.lean)
-- reads: the book of the bytes that unpack gives (unpack_read).

open Quan Term

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace Sound

open Supersolver

-- Forms
-- -----

def modeF : Compact.Mode → Term
  | .idle => ctor "compact_3a_Mode.idle" []
  | .tag t => ctor "compact_3a_Mode.tag" [byte t]
  | .ref bs => ctor "compact_3a_Mode.ref" [bytes bs]

def stF (u : Compact.St) : Term := ctor "compact_3a_Unpack" [bytes u.out, Form.texts u.parts, Form.texts u.opens, modeF u.mode]

def runF (s : List Term) : Term := ctor "compact_3a_Run" [Form.some (list s), ctor "None" []]

def bf (b : Bool) : Term := Form.bool b

-- Reductions
-- ----------

def unp (k : String) : String := "compact_3a_Unpack." ++ k
def uF (out parts opens mode : Term) : Term := ctor "compact_3a_Unpack" [out, parts, opens, mode]
def idleF : Term := ctor "compact_3a_Mode.idle" []

wreds! u_go [unp "next"] := [("Nil", cl (unp "go") [(Q1, ctor "Nil" []), (Q1, Var 0)]),
  ("Some", cl (unp "go") [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Some" [Var 2])])]
wreds! u_next [unp "idle", "List.append", unp "add", unp "copy", unp "part", "U32.to__nat", unp "index", "Num.next", "Byte.to__u32", "U32.is__eq",
    "U32.lit253", "U32.lit254", "U32.lit255", "U32.lit6"] :=
  [("idle", cl (unp "next") [(Q1, uF (Var 0) (Var 1) (Var 2) idleF), (Q2, Var 3)]),
   ("tag", cl (unp "next") [(Q1, uF (Var 0) (Var 1) (Var 2) (ctor "compact_3a_Mode.tag" [Var 4])), (Q2, Var 3)]),
   ("ref0", cl (unp "next") [(Q1, uF (Var 0) (Var 1) (Var 2) (ctor "compact_3a_Mode.ref" [list []])), (Q2, Var 3)]),
   ("ref1", cl (unp "next") [(Q1, uF (Var 0) (Var 1) (Var 2) (ctor "compact_3a_Mode.ref" [list [Var 4]])), (Q2, Var 3)]),
   ("ref2", cl (unp "next") [(Q1, uF (Var 0) (Var 1) (Var 2) (ctor "compact_3a_Mode.ref" [list [Var 4, Var 5]])), (Q2, Var 3)]),
   ("ref3", cl (unp "next") [(Q1, uF (Var 0) (Var 1) (Var 2) (ctor "compact_3a_Mode.ref" [ctor "Con" [Var 4, ctor "Con" [Var 5, ctor "Con" [Var 6, Var 7]]]])), (Q2, Var 3)])]
wreds! u_idle [unp "end", "List.append", unp "add"] :=
  [("begin", cl (unp "idle") [(Q1, bf true), (Q1, Var 0), (Q1, Var 1), (Q1, Var 2), (Q2, Var 3), (Q1, Var 4), (Q1, Var 5), (Q1, Var 6)]),
  ("end", cl (unp "idle") [(Q1, bf false), (Q1, bf true), (Q1, Var 0), (Q1, Var 1), (Q2, Var 2), (Q1, Var 3), (Q1, Var 4), (Q1, Var 5)]),
  ("ref", cl (unp "idle") [(Q1, bf false), (Q1, bf false), (Q1, bf true), (Q1, Var 0), (Q2, Var 1), (Q1, Var 2), (Q1, Var 3), (Q1, Var 4)]),
  ("tag", cl (unp "idle") [(Q1, bf false), (Q1, bf false), (Q1, bf false), (Q1, bf true), (Q2, Var 0), (Q1, Var 1), (Q1, Var 2), (Q1, Var 3)]),
  ("tok", cl (unp "idle") [(Q1, bf false), (Q1, bf false), (Q1, bf false), (Q1, bf false), (Q2, Var 0), (Q1, Var 1), (Q1, Var 2), (Q1, Var 3)])]
wreds! u_end [unp "ended", "Bool.and", unp "one", unp "run", "U32.is__lt", "U32.from__nat", "List.length", unp "ROOM", unp "empty"] :=
  [("Con", cl (unp "end") [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, Var 2), (Q2, Var 3)])]
wreds! u_ended := [("True", cl (unp "ended") [(Q1, bf true), (Q1, Var 0)])]
wreds! u_copy ["List.append", unp "add"] := [("Some", cl (unp "copy") [(Q1, ctor "Some" [Var 0]), (Q1, Var 1), (Q1, Var 2), (Q1, Var 3)])]
wreds! u_part ["List.get", "List.reverse"] := [("all", cl (unp "part") [(Q1, Var 0), (Q1, Var 1)])]
wreds! u_rev ["List.reverse.go"] := [("all", cl "List.reverse" [(Q0, Lab "Q2"), (Q0, Var 0), (Q1, Var 1)])]
wreds! u_rev_go := [("Nil", cl "List.reverse.go" [(Q0, Lab "Q2"), (Q0, Var 0), (Q1, ctor "Nil" []), (Q1, Var 1)]),
  ("Con", cl "List.reverse.go" [(Q0, Lab "Q2"), (Q0, Var 0), (Q1, ctor "Con" [Var 1, Var 2]), (Q1, Var 3)])]
wreds! u_add ["List.append"] := [("Nil", cl (unp "add") [(Q1, ctor "Nil" []), (Q2, Var 0)]), ("Con", cl (unp "add") [(Q1, ctor "Con" [Var 0, Var 1]), (Q2, Var 2)])]
wreds! u_run ["Book.read.step"] := [("Nil", cl (unp "run") [(Q1, ctor "Nil" []), (Q1, Var 0)]),
  ("None", cl (unp "run") [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "compact_3a_Run" [Var 2, ctor "None" []])]),
  ("Some", cl (unp "run") [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "compact_3a_Run" [Var 2, ctor "Some" [Var 3]])])]
wreds! u_one := [("one", cl (unp "one") [(Q1, ctor "compact_3a_Run" [ctor "Some" [ctor "Con" [Var 0, ctor "Nil" []]], ctor "None" []])])]
wreds! u_text := [("idle", cl (unp "text") [(Q1, ctor "Some" [uF (Var 0) (Var 1) (ctor "Nil" []) idleF])])]
wreds! u_book ["Book.read"] := [("Some", cl (unp "book") [(Q1, ctor "Some" [Var 0])])]
wreds! u_read [unp "go", unp "start"] := [("all", cl (unp "read") [(Q1, Var 0)])]
wreds! u_start := [("all", Ref (unp "start"))]
wreds! u_empty := [("all", Ref (unp "empty"))]
wreds! u_lit := [("a", Ref "U32.lit253"), ("b", Ref "U32.lit254"), ("c", Ref "U32.lit255"), ("d", Ref "U32.lit6")]
wreds! u_index := [("Num", cl (unp "index") [(Q1, ctor "Num" [Var 0, Var 1])])]
wreds! u_band := [("True", cl "Bool.and" [(Q1, bf true), (Q1, Var 0)])]
wreds! u_len := [("Nil", cl "List.length" [(Q0, Var 0), (Q0, Var 1), (Q1, ctor "Nil" [])]),
  ("Con", cl "List.length" [(Q0, Var 0), (Q0, Var 1), (Q1, ctor "Con" [Var 2, Var 3])])]
wreds! u_room ["U32.lit8388608"] := [("lit", Ref (unp "ROOM"))]
wreds! u_rlit := [("lit", Ref "U32.lit8388608")]

-- Facts
-- -----

variable {B : Book} [Whole B]

theorem app_bytes {a b : List UInt8} {A : Qt B} : ⟪"List.append" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (bytes a)) Q1 (mk B (bytes b))⟫ = mk B (bytes (a ++ b)) := by
  have e := names_append (B := B) (A := A) (xs := a.map byte) (ys := b.map byte)
  rw [← List.map_append] at e
  exact e

theorem add_q : ∀ {os : List (List UInt8)} {t : List UInt8},
    ⟪"compact_3a_Unpack.add" Q1 (mk B (Form.texts os)) Q2 (mk B (bytes t))⟫ = mk B (Form.texts (os.map (· ++ t)))
  | [], t => u_add.Nil _
  | o :: os, t => by
    refine (u_add.Con (mk B (bytes o)) (mk B (Form.texts os)) (mk B (bytes t))).trans ?_
    rw [app_bytes, add_q]
    rfl

theorem len_q : ∀ {ps : List (List UInt8)} {A C : Qt B}, ⟪"List.length" Q0 A Q0 C Q1 (mk B (Form.texts ps))⟫ = mk B (Form.nat ps.length)
  | [], A, C => u_len.Nil A C
  | p :: ps, A, C => by
    refine (u_len.Con A C (mk B (bytes p)) (mk B (Form.texts ps))).trans ?_
    rw [len_q]
    rfl

theorem from_nat_q : ⟪"U32.from__nat" Q1 (mk B (Form.nat m))⟫ = mk B (Ops.u32 (Ops.fnV m)) :=
  steps_q (Ops.u32_from_nat_steps ⟨wops «wholeVersion.U32.from__nat», wops «wholeVersion.U32.lit0»,
    ⟨wops «wholeVersion.U32.inc», wops «wholeVersion.Word.inc»⟩⟩) plain_u32

theorem u32_lt_q : ⟪"U32.is__lt" Q1 (mk B (Ops.u32 v)) Q1 (mk B (Ops.u32 w))⟫ = mk B (Form.bool (Ops.cmpV 32 v w == .lt)) :=
  steps_q (Ops.u32_is_steps (wops «wholeVersion.U32.is__lt») (Ops.value_ref (wops «wholeVersion.Cmp.is__lt») rfl)
    (fun _ => Ops.is_lt_steps (wops «wholeVersion.Cmp.is__lt»))
    ⟨wops «wholeVersion.U32.cmp», ⟨wops «wholeVersion.Word.cmp», wops «wholeVersion.Word.cmp.fin», wops «wholeVersion.Bool.cmp»⟩⟩) plain_bool

-- at most ROOM parts
theorem room_q (h : n < Compact.ROOM) :
    ⟪"U32.is__lt" Q1 (⟪"U32.from__nat" Q1 (mk B (Form.nat n))⟫) Q1 (mk B (Ref "compact_3a_Unpack.ROOM"))⟫ = mk B (Form.bool true) := by
  rw [from_nat_q, show mk B (Ref "compact_3a_Unpack.ROOM") = mk B (Ops.u32 8388608) from u_room.lit.trans u_rlit.lit, u32_lt_q, Ops.cmpV_eq, Ops.fnV_mod]
  simp only [Compact.ROOM] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp [Nat.compare_eq_lt.2 h]

theorem eq_lit {x : UInt8} (e : mk B (Ref k) = mk B (Ops.u32 v)) (hv : v < 256) :
    ⟪"U32.is__eq" Q1 (⟪"Byte.to__u32" Q1 (mk B (byte x))⟫) Q1 (mk B (Ref k))⟫ = mk B (Form.bool (x == UInt8.ofNat v)) := by
  rw [e]; exact is_letter hv

-- the steps of Bk.Book.read, as those of the reader's model
theorem run_q (hr : Contains B reader) : ∀ {p : List UInt8} {s s' : List Term}, (∀ x ∈ s, Value B x) → Read.run p s = some s' →
    ⟪"compact_3a_Unpack.run" Q1 (mk B (bytes p)) Q1 (mk B (runF s))⟫ = mk B (runF s')
  | [], s, s', _, h => by
    simp only [Read.run, Option.some.injEq] at h
    subst h
    exact u_run.Nil _
  | [_], _, _, _, h => by simp [Read.run] at h
  | t :: b :: p, s, s', hs, h => by
    obtain ⟨s1, e1, e2⟩ : ∃ s1, Read.token t.toNat b s = some s1 ∧ Read.run p s1 = some s' := by
      simp only [Read.run] at h
      cases h' : Read.token t.toNat b s <;> simp_all
    obtain ⟨n, st, vs⟩ := step_run hr hs e1
    have hq : ⟪"Book.read.step" Q1 (mk B (Form.some (list s))) Q1 (mk B (byte t)) Q1 (mk B (byte b))⟫ = mk B (Form.some (list s1)) :=
      mk_eq.2 ⟨_, Runs.pars (Code.lv (B := B)).1 ⟨n, st, vs⟩, .refl⟩
    refine (u_run.None (mk B (byte t)) (mk B (bytes (b :: p))) (mk B (Form.some (list s)))).trans ?_
    refine (u_run.Some (mk B (byte b)) (mk B (bytes p)) (mk B (Form.some (list s))) (mk B (byte t))).trans ?_
    rw [hq]
    exact run_q hr (value_list_of (value_tup_iff.1 (value_tup_iff.1 vs).2).1) e2

theorem one_q (hr : Contains B reader) (h : Compact.one p = true) :
    ⟪"compact_3a_Unpack.one" Q1 (⟪"compact_3a_Unpack.run" Q1 (mk B (bytes p)) Q1 (mk B (Ref "compact_3a_Unpack.empty"))⟫)⟫ = mk B (Form.bool true) := by
  unfold Compact.one at h
  split at h
  · rename_i x e
    rw [show mk B (Ref "compact_3a_Unpack.empty") = mk B (runF []) from u_empty.all, run_q hr (by simp) e]
    exact u_one.one (B := B) (mk B x)
  · cases h

theorem rev_go_q : ∀ {ps acc : List (List UInt8)} {A : Qt B},
    ⟪"List.reverse.go" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (Form.texts ps)) Q1 (mk B (Form.texts acc))⟫ = mk B (Form.texts (ps.reverse ++ acc))
  | [], acc, A => u_rev_go.Nil A _
  | p :: ps, acc, A => by
    refine (u_rev_go.Con A (mk B (bytes p)) (mk B (Form.texts ps)) (mk B (Form.texts acc))).trans ?_
    refine (rev_go_q (ps := ps) (acc := p :: acc)).trans ?_
    rw [List.reverse_cons, List.append_assoc]
    rfl

theorem get_q : ∀ {ps : List (List UInt8)} {i : Nat} {p : List UInt8} {A : Qt B}, ps[i]? = some p →
    ⟪"List.get" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (Form.texts ps)) Q1 (mk B (Form.nat i))⟫ = qCtor "Some" [mk B (bytes p)]
  | [], _, _, _, h => by simp at h
  | q :: ps, 0, p, A, h => by
    cases h
    exact list_get.Zero A (mk B (bytes q)) (mk B (Form.texts ps))
  | q :: ps, i + 1, p, A, h => (list_get.Succ A (mk B (bytes q)) (mk B (Form.texts ps)) (mk B (Form.nat i))).trans (get_q (by simpa using h))

theorem part_eq : ∀ {ps : List (List UInt8)} {i : Nat}, Compact.part i ps = ps.reverse[i]?
  | [], _ => by simp [Compact.part]
  | p :: ps, i => by
    simp only [Compact.part, List.reverse_cons]
    by_cases e : i = ps.length
    · subst e; simp
    · simp only [e, ↓reduceIte]
      rw [part_eq]
      by_cases l : i < ps.length
      · rw [List.getElem?_append_left (by simpa using l)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

-- the part i
theorem part_q {ps : List (List UInt8)} {i : Nat} {p : List UInt8} (h : Compact.part i ps = some p) :
    ⟪"compact_3a_Unpack.part" Q1 (mk B (Form.nat i)) Q1 (mk B (Form.texts ps))⟫ = qCtor "Some" [mk B (bytes p)] := by
  refine (u_part.all (mk B (Form.nat i)) (mk B (Form.texts ps))).trans ?_
  have r : ∀ {A : Qt B}, ⟪"List.reverse" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (Form.texts ps))⟫ = mk B (Form.texts ps.reverse) := by
    intro A
    refine (u_rev.all A (mk B (Form.texts ps))).trans ?_
    refine (rev_go_q (ps := ps) (acc := [])).trans ?_
    rw [List.append_nil]
  rw [r]
  exact get_q (part_eq ▸ h)

theorem four_number (a b c : UInt8) : four (Compact.number a b c) = [0, a, b, c] ∧ Compact.number a b c < 2 ^ 32 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  have h0 : UInt8.toNat 0 = 0 := rfl
  refine ⟨?_, by simp only [Compact.number]; omega⟩
  simp only [four, Compact.number, List.cons.injEq, and_true, ← UInt8.toNat_inj, UInt8.toNat_ofNat', h0]
  omega

-- the number of a ref
theorem u_index_q (a b c : UInt8) :
    ⟪"U32.to__nat" Q1 (⟪"compact_3a_Unpack.index" Q1 (⟪"Num.next" Q1 (mk B (bytes [0, a, b, c]))⟫)⟫)⟫ = mk B (Form.nat (Compact.number a b c)) := by
  obtain ⟨e, lt⟩ := four_number a b c
  have := num_q (B := B) (rest := []) lt
  rw [List.append_nil, e] at this
  rw [this]
  refine (congrArg (fun y => ⟪"U32.to__nat" Q1 y⟫) (u_index.Num (mk B (Ops.u32 (Compact.number a b c))) (mk B (bytes [])))).trans ?_
  rw [to_nat_q, Nat.mod_eq_of_lt lt]

def stQ (B : Book) (u : Compact.St) : Qt B := mk B (stF u)

theorem u_put_q (u : Compact.St) (t : List UInt8) (A : Qt B) :
    qCtor "Some" [qCtor "compact_3a_Unpack" [⟪"List.append" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (bytes u.out)) Q1 (mk B (bytes t))⟫,
      mk B (Form.texts u.parts), ⟪"compact_3a_Unpack.add" Q1 (mk B (Form.texts u.opens)) Q2 (mk B (bytes t))⟫, mk B idleF]] =
      qCtor "Some" [stQ B (u.put t)] := by
  rw [app_bytes, add_q]
  rfl

theorem ref_more_q (out : List UInt8) (parts opens : List (List UInt8)) (bs : List UInt8) (x : UInt8) (A : Qt B) :
    qCtor "Some" [qCtor "compact_3a_Unpack" [mk B (bytes out), mk B (Form.texts parts), mk B (Form.texts opens),
      qCtor "compact_3a_Mode.ref" [⟪"List.append" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (bytes bs)) Q1 (mk B (bytes [x]))⟫]]] =
      qCtor "Some" [stQ B ⟨out, parts, opens, .ref (bs ++ [x])⟩] := by
  rw [app_bytes]
  rfl

-- what St.next does to u, Unpack.next does to its form
theorem u_next_q (hr : Contains B reader) {u u' : Compact.St} {x : UInt8} (h : u.next x = some u') :
    ⟪"compact_3a_Unpack.next" Q1 (stQ B u) Q2 (mk B (byte x))⟫ = qCtor "Some" [stQ B u'] := by
  obtain ⟨out, parts, opens, mode⟩ := u
  cases mode with
  | idle =>
    refine (u_next.idle (mk B (bytes out)) (mk B (Form.texts parts)) (mk B (Form.texts opens)) (mk B (byte x))).trans ?_
    rw [eq_lit (v := 253) u_lit.a (by omega), eq_lit (v := 254) u_lit.b (by omega), eq_lit (v := 255) u_lit.c (by omega), eq_lit (v := 6) u_lit.d (by omega)]
    simp only [Compact.St.next] at h
    by_cases e1 : x = 253
    · simp only [e1, ↓reduceIte] at h
      cases h
      simp only [e1]
      exact u_idle.begin _ _ _ _ _ _ _
    simp only [e1, ↓reduceIte] at h
    by_cases e2 : x = 254
    · simp only [e2, ↓reduceIte] at h
      rw [show (x == UInt8.ofNat 253) = false by simp [e1], show (x == UInt8.ofNat 254) = true by simp [e2]]
      refine (u_idle.end _ _ _ _ _ _).trans ?_
      match opens, h with
      | p :: rest, h =>
        simp only at h
        by_cases hc : Compact.one p = true ∧ parts.length < Compact.ROOM
        · simp only [hc] at h
          cases h
          refine (u_end.Con (mk B (bytes p)) (mk B (Form.texts rest)) (mk B (bytes out)) (mk B (Form.texts parts))).trans ?_
          rw [one_q hr hc.1, len_q, room_q hc.2]
          refine (congrArg (fun y => ⟪"compact_3a_Unpack.ended" Q1 y Q1 _⟫) (u_band.True _)).trans ?_
          exact u_ended.True _
        · simp only [hc, ↓reduceIte] at h
          cases h
      | [], h => cases h
    simp only [e2, ↓reduceIte] at h
    by_cases e3 : x = 255
    · simp only [e3, ↓reduceIte] at h
      cases h
      rw [show (x == UInt8.ofNat 253) = false by simp [e1], show (x == UInt8.ofNat 254) = false by simp [e2], show (x == UInt8.ofNat 255) = true by simp [e3]]
      exact u_idle.ref _ _ _ _ _
    simp only [e3, ↓reduceIte] at h
    rw [show (x == UInt8.ofNat 253) = false by simp [e1], show (x == UInt8.ofNat 254) = false by simp [e2],
      show (x == UInt8.ofNat 255) = false by simp [e3]]
    by_cases e4 : x = 6
    · simp only [e4, ↓reduceIte] at h
      cases h
      rw [show (x == UInt8.ofNat 6) = true by simp [e4]]
      simp only [e4]
      exact u_idle.tag _ _ _ _
    · simp only [e4, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [show (x == UInt8.ofNat 6) = false by simp [e4]]
      refine (u_idle.tok (mk B (byte x)) (mk B (bytes out)) (mk B (Form.texts parts)) (mk B (Form.texts opens))).trans ?_
      exact u_put_q ⟨out, parts, opens, .idle⟩ [x, 0] _
  | tag t =>
    simp only [Compact.St.next, Option.some.injEq] at h
    subst h
    refine (u_next.tag (mk B (bytes out)) (mk B (Form.texts parts)) (mk B (Form.texts opens)) (mk B (byte x)) (mk B (byte t))).trans ?_
    exact u_put_q ⟨out, parts, opens, .idle⟩ [t, x] _
  | ref bs =>
    match bs, h with
    | [], h =>
      simp only [Compact.St.next, Option.some.injEq] at h
      subst h
      exact (u_next.ref0 (mk B (bytes out)) (mk B (Form.texts parts)) (mk B (Form.texts opens)) (mk B (byte x))).trans (ref_more_q out parts opens [] x _)
    | [a], h =>
      simp only [Compact.St.next, Option.some.injEq] at h
      subst h
      exact (u_next.ref1 (mk B (bytes out)) (mk B (Form.texts parts)) (mk B (Form.texts opens)) (mk B (byte x)) (mk B (byte a))).trans (ref_more_q out parts opens [a] x _)
    | [a, b], h =>
      simp only [Compact.St.next] at h
      cases hp : Compact.part (Compact.number a b x) parts with
      | none => rw [hp] at h; cases h
      | some q =>
        rw [hp] at h
        cases h
        refine (u_next.ref2 (mk B (bytes out)) (mk B (Form.texts parts)) (mk B (Form.texts opens)) (mk B (byte x)) (mk B (byte a)) (mk B (byte b))).trans ?_
        rw [show qTup Q1 (mk B (Lab "Con")) _ = mk B (bytes [0, a, b, x]) from rfl, u_index_q, part_q hp]
        refine (u_copy.Some _ _ _ _).trans ?_
        exact u_put_q ⟨out, parts, opens, .idle⟩ q _
    | a :: b :: c :: more, h =>
      simp only [Compact.St.next, Option.some.injEq] at h
      subst h
      exact (u_next.ref3 (mk B (bytes out)) (mk B (Form.texts parts)) (mk B (Form.texts opens)) (mk B (byte x)) (mk B (byte a)) (mk B (byte b)) (mk B (byte c)) (mk B (bytes more))).trans (ref_more_q out parts opens (a :: b :: c :: more) x _)

theorem go_q (hr : Contains B reader) : ∀ {c : List UInt8} {u u' : Compact.St}, c.foldlM Compact.St.next u = some u' →
    ⟪"compact_3a_Unpack.go" Q1 (mk B (bytes c)) Q1 (qCtor "Some" [stQ B u])⟫ = qCtor "Some" [stQ B u']
  | [], u, u', h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact u_go.Nil _
  | x :: c, u, u', h => by
    simp only [List.foldlM_cons] at h
    cases e : u.next x with
    | none => rw [e] at h; cases h
    | some u1 =>
      rw [e] at h
      refine (u_go.Some (mk B (byte x)) (mk B (bytes c)) (stQ B u)).trans ?_
      rw [u_next_q hr e]
      exact go_q hr h

-- LAW: Unpack.read reads the book of the bytes that unpack gives
theorem unpack_read (hr : Contains B reader) {c : List UInt8} (h : Compact.unpack c = some (write bk)) :
    ⟪"compact_3a_Unpack.read" Q1 (mk B (bytes c))⟫ = mk B (Form.some (Form.defs bk.defs)) := by
  unfold Compact.unpack at h
  split at h
  · rename_i out parts e
    cases h
    refine (u_read.all (mk B (bytes c))).trans ?_
    rw [show mk B (Ref "compact_3a_Unpack.start") = stQ B Compact.start from u_start.all]
    refine (congrArg (fun y => ⟪"compact_3a_Unpack.book" Q1 (⟪"compact_3a_Unpack.text" Q1 y⟫)⟫) (go_q hr e)).trans ?_
    refine (congrArg (fun y => ⟪"compact_3a_Unpack.book" Q1 y⟫) (u_text.idle (B := B) (mk B (bytes (write bk))) (mk B (Form.texts parts)))).trans ?_
    refine (u_book.Some (B := B) (mk B (bytes (write bk)))).trans ?_
    exact book_read hr
  · cases h

end Sound
