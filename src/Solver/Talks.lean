import Solver.Whole.Program

-- Talks
-- =====
--
-- found_whole_statement (src/Solver/Whole.lean) for a host that writes down what it did: a talk for each session of the
-- solver's program. A talk says where each piece of the book is in the file of its compact bytes, not the piece, so it is
-- small. A run of Talk.sentAll and Talks.foundAll on the talks says that they judge the whole book, when the file's bytes
-- unpack to those of the book (Talks.judged): the bytes that pack writes do (Compact.unpack_pack).

open Quan Term

namespace Supersolver

-- a command after the book, with one question for each name; and a page, with its five numbers and its whole reply
inductive Turn
  | ask (ks : List String)
  | page (fuel answers witnesses cores keys : Nat) (reply : List UInt8)

-- one session: the place in the file and the count of bytes of each piece of the book, the fuel to open it, and the turns after it
structure Talk where
  chunks : List (Nat × Nat)
  fuel : Nat
  turns : List Turn

def Turn.bytes : Turn → List UInt8
  | ask ks => askBatch (ks.map ([·]))
  | page f a n m l _ => askPage f a n m l

-- what the host sent, when bs are the bytes of the file. The book has no holes
def Talk.requests (bs : List UInt8) (t : Talk) : List (List UInt8) :=
  beginBook :: (t.chunks.map fun c => (bs.drop c.1).take c.2).map moreBook ++ openBook t.fuel [] :: t.turns.map Turn.bytes

-- the talk is true: a session of the module w gave its replies to the pages for these requests
def Talk.Served (B : Book) (w : List UInt8) (bs : List UInt8) (t : Talk) : Prop :=
  ∃ rs, Serves B w (t.requests bs) rs ∧
    ∀ (i f a n m l : Nat) (r : List UInt8), t.turns[i]? = some (.page f a n m l r) → rs[t.chunks.length + 2 + i]? = some r

-- the pieces go from the place i to the end, size, with no gap and nothing twice
def Talk.sentFrom (size : Nat) : (i : Nat) → List (Nat × Nat) → Bool
  | i, [] => i == size
  | i, c :: cs => c.1 == i && sentFrom size (i + c.2) cs

def Talk.sentAll (size : Nat) (t : Talk) : Bool := Talk.sentFrom size 0 t.chunks

-- the number of four bytes
def fourNat (a b c d : UInt8) : Nat := a.toNat * 2 ^ 24 + b.toNat * 2 ^ 16 + c.toNat * 2 ^ 8 + d.toNat

-- the questions of the rows of a reply that has no other row than a found with no bodies, so that no def comes after them. A
-- reply with another row counts for nothing: the last pages of a batch of which all is found have none
def readFound (ps : Array Nat) : List UInt8 → List Nat
  | [0, 0, 0, 0, 0, 0, 11, 0] => ps.toList
  | 49 :: 1 :: a :: b :: c :: d :: bs => readFound (ps.push (fourNat a b c d)) bs
  | _ => []

def pageFound : List UInt8 → List Nat
  | _ :: _ :: _ :: _ :: _ :: bs => readFound #[] bs
  | _ => []

-- the names that the pages find, when the last ask before them has the names batch
def foundFrom (batch : Array String) : List Turn → List String
  | [] => []
  | .ask ks :: ts => foundFrom ks.toArray ts
  | .page _ _ _ _ _ r :: ts => (pageFound r).filterMap (batch[·]?) ++ foundFrom batch ts

def Talk.found (t : Talk) : List String :=
  match t.turns with
  | .ask ks :: ts => foundFrom ks.toArray ts
  | _ => []

-- the talks find each of these names
def Talks.foundAll (names : List String) (talks : List Talk) : Bool :=
  let found := Std.HashSet.ofList (talks.flatMap Talk.found)
  names.all (found.contains ·)

-- What they say
-- -------------

theorem four_fourNat : four (fourNat a b c d) = [a, b, c, d] ∧ fourNat a b c d < 2 ^ 32 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  refine ⟨?_, by simp only [fourNat]; omega⟩
  simp only [four, fourNat, List.cons.injEq, and_true, ← UInt8.toNat_inj, UInt8.toNat_ofNat']
  omega

theorem readFound_eq (bs : List UInt8) (ps : Array Nat) (h : p ∈ readFound ps bs) :
    ∃ qs : List Nat, bs = (qs.map fun q => ((49 : UInt8), (1 : UInt8), q)).flatMap rowBytes ++ List.replicate 6 0 ++ write (Book.of []) ∧
      p ∈ ps.toList ++ qs ∧ ∀ q ∈ qs, q < 2 ^ 32 := by
  fun_induction readFound ps bs with
  | case1 ps => exact ⟨[], by simp [write, Write.tok, Book.of, List.replicate], by simpa using h, by simp⟩
  | case2 ps a b c d bs ih =>
    obtain ⟨qs, e, hp, hq⟩ := ih h
    refine ⟨fourNat a b c d :: qs, ?_, by simpa [or_assoc] using hp, by simpa [four_fourNat.2] using hq⟩
    simp [rowBytes, four_fourNat.1, e]
  | case3 => simp at h

theorem pageFound_finds (h : p ∈ pageFound r) : Finds r p [] := by
  unfold pageFound at h
  split at h
  · rename_i done a b c d bs
    obtain ⟨qs, e, hp, hq⟩ := readFound_eq _ _ h
    simp only [List.nil_append] at hp
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hp
    refine ⟨done, fourNat a b c d, xs.map fun q => (49, 1, q), 1, ys.map fun q => (49, 1, q), [], hq p hp, ?_, ?_, .inl ⟨rfl, rfl⟩⟩
    · intro x hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    · rw [four_fourNat.1, e]; simp
  · cases h

def Turn.isPage : Turn → Bool
  | page .. => true
  | ask _ => false

-- where a name that is found comes from: the ask before its page, with no other ask between them
theorem foundFrom_mem : ∀ {ts : List Turn} {ks : List String} {xs ps : List Turn}, (∀ t ∈ ps, t.isPage) → k ∈ foundFrom ks.toArray ts →
    ∃ xs' ks' ps' f a n m l r ys p, xs ++ .ask ks :: ps ++ ts = xs' ++ .ask ks' :: ps' ++ .page f a n m l r :: ys ∧
      (∀ t ∈ ps', t.isPage) ∧ p ∈ pageFound r ∧ ks'[p]? = some k
  | [], _, _, _, _, h => by cases h
  | .ask ks' :: ts, ks, xs, ps, _, h => by
    have := foundFrom_mem (ts := ts) (xs := xs ++ .ask ks :: ps) (ps := []) (by simp) h
    simpa using this
  | .page f a n m l r :: ts, ks, xs, ps, hp, h => by
    simp only [foundFrom, List.mem_append, List.mem_filterMap] at h
    rcases h with ⟨p, h, e⟩ | h
    · exact ⟨xs, ks, ps, f, a, n, m, l, r, ts, p, rfl, hp, h, by simpa using e⟩
    · have := foundFrom_mem (ts := ts) (xs := xs) (ps := ps ++ [.page f a n m l r])
        (fun t ht => (List.mem_append.1 ht).elim (hp t) fun ht => by simp [List.mem_singleton.1 ht, Turn.isPage]) h
      simpa using this

theorem sent_pieces {bs : List UInt8} : ∀ {cs : List (Nat × Nat)} {i : Nat}, Talk.sentFrom bs.length i cs = true →
    bs.take i ++ (cs.map fun c => (bs.drop c.1).take c.2).flatten = bs
  | [], i, h => by
    simp only [Talk.sentFrom, beq_iff_eq] at h
    simp [h]
  | c :: cs, i, h => by
    simp only [Talk.sentFrom, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [List.map_cons, List.flatten_cons, ← List.append_assoc, ← List.take_add]
    exact sent_pieces h

-- a turn as an act, which leaves the book as it is
def Turn.act (t : Turn) : Act := .other t.bytes (by cases t <;> simp [Turn.bytes, askBatch, askPage])

theorem acts_on {ts : List Turn} : (ts.map Turn.act).foldl Act.on x = x := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

theorem Talk.foundIn {t : Talk} (h : t.Served B w c) (hu : Compact.unpack c = some (write bk)) (hs : t.sentAll c.length = true) (hk : k ∈ t.found) :
    FoundIn B w bk [] [] k := by
  obtain ⟨rs, hr, hp⟩ := h
  unfold Talk.found at hk
  split at hk
  · rename_i ks ts e
    obtain ⟨xs, ks', ps, f, a, n, m, l, r, ys, p, e', hps, h, hn⟩ := foundFrom_mem (xs := []) (ps := []) (by simp) hk
    simp only [List.nil_append, List.cons_append, ← e] at e'
    refine ⟨[], t.chunks.map fun d => (c.drop d.1).take d.2, t.fuel, bk, [], xs.map Turn.act, ks'.map ([·]), ps.map Turn.bytes,
      askPage f a n m l, ys.map Turn.bytes, rs, r, p, [k], ?_, ?_, ?_, acts_on, ?_, pageFound_finds h, by simp [hn], by simp⟩
    · have o : (xs.map Turn.act).map Act.bytes = xs.map Turn.bytes := by simp [Turn.act, Act.bytes, Function.comp_def]
      simpa [Talk.requests, e', o, Turn.bytes] using hr
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨_, _, _, _, _, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
        cases t with
        | page => exact ⟨_, _, _, _, _, rfl⟩
        | ask => exact absurd (hps _ ht) (by simp [Turn.isPage])
    · rw [show (t.chunks.map fun d => (c.drop d.1).take d.2).flatten = c by simpa using sent_pieces (i := 0) hs]; exact hu
    · rw [← hp (xs.length + (ps.length + 1)) f a n m l r (by rw [e', List.getElem?_append_right (by simp)]; simp)]
      congr 1
      simp; omega
  · cases hk

-- the talks find each def of the book
theorem Talks.found_each {talks : List Talk} (h : ∀ t ∈ talks, t.Served B w c) (hu : Compact.unpack c = some (write bk))
    (hs : talks.all (Talk.sentAll c.length) = true) (hf : Talks.foundAll (bk.defs.map (·.k)) talks = true) :
    ∀ d ∈ bk.defs, FoundIn B w bk [] [] d.k := by
  intro d hd
  have := List.all_eq_true.1 hf d.k (List.mem_map_of_mem hd)
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap] at this
  obtain ⟨t, ht, hk⟩ := this
  exact Talk.foundIn (h t ht) hu (List.all_eq_true.1 hs t ht) hk

-- The proof of the program
-- ------------------------

-- found_whole: what a book must have (missing), and the law for each book that has it
structure WholeLaw where
  missing : Book → Book → List String
  found_whole : found_whole_statement missing

-- the one place for the theorem. If this is none, a run of the solver is only a forecast (scripts/Judge.lean)
def whole : Option WholeLaw := some ⟨missingWhole, found_whole⟩

-- what the book B of src/main.bend lacks to say that the program S is a solver that is right
def lackingWhole (B S : Book) : List String := Trusted.missing B ++ whole.elim [] (·.missing B (prune S))

-- The solver judged the whole book bk: a run of three functions on the talks says it, for a solver S that is the one of the sound
-- book B, when the host sent the compact bytes that pack writes for bk. B is a book that was accepted before, and not bk: with
-- B = bk this says nothing. Nothing here tests that w is the binary that B's compiler writes for S (Compiled B S w)
theorem Talks.judged {talks : List Talk} (hl : whole = some law) (hc : Book.Sound B) (hB : lackingWhole B S = []) (hw : Compiled B S w)
    (h : ∀ t ∈ talks, t.Served B w (Compact.pack bk).data.toList) (hs : talks.all (Talk.sentAll (Compact.pack bk).size) = true)
    (hf : Talks.foundAll (bk.defs.map (·.k)) talks = true) :
    (bk.defs.map (·.k)).Nodup ∧ Book.WellTyped bk ∧ Book.Live bk := by
  simp only [lackingWhole, hl, Option.elim_some, List.append_eq_nil_iff] at hB
  have := law.found_whole B S w hc hB.1 hB.2 hw bk [] [] (Talks.found_each h Compact.unpack_pack (by simpa using hs) hf)
  rwa [fill_nil] at this

end Supersolver
