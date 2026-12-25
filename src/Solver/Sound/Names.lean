import Joining

-- Names
-- =====
--
-- A name of the Bend theory is any list of bytes, and one of the kernel is a String, valid UTF-8. So
-- the values of our Term are read through a one to one map nm of the Strings onto all the lists of
-- bytes, which gives each name of a finite list its UTF-8 bytes (naming): Strings and lists of bytes
-- are both as many as the Nats.

namespace Sound

-- a one to one map from α onto β, with its inverse
structure Same (α β : Type) where
  to : α → β
  of : β → α
  of_to : ∀ a, of (to a) = a
  to_of : ∀ b, to (of b) = b

def Same.symm (e : Same α β) : Same β α := ⟨e.of, e.to, e.to_of, e.of_to⟩

def Same.trans (e : Same α β) (f : Same β γ) : Same α γ :=
  ⟨f.to ∘ e.to, e.of ∘ f.of, fun a => by simp [f.of_to, e.of_to], fun b => by simp [f.to_of, e.to_of]⟩

theorem Same.inj (e : Same α β) (h : e.to a = e.to b) : a = b := by rw [← e.of_to a, h, e.of_to]

-- lists of numbers below k + 1, as numbers
def number (k : Nat) : List (Fin (k + 1)) → Nat
  | [] => 0
  | d :: ds => 1 + d.val + (k + 1) * number k ds

def digits (k : Nat) (n : Nat) : List (Fin (k + 1)) :=
  match n with
  | 0 => []
  | n + 1 => ⟨n % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :: digits k (n / (k + 1))
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

theorem digits_number : digits k (number k ds) = ds := by
  induction ds with
  | nil => simp [number, digits]
  | cons d ds ih =>
    have h1 : 1 + d.val + (k + 1) * number k ds = (d.val + (k + 1) * number k ds) + 1 := by omega
    rw [number, h1, digits]
    have hm : (d.val + (k + 1) * number k ds) % (k + 1) = d.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    have hd : (d.val + (k + 1) * number k ds) / (k + 1) = number k ds := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt d.isLt, Nat.zero_add]
    simp only [hm, hd, ih]

theorem number_digits : number k (digits k n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp [digits, number]
    | succ n =>
      rw [digits, number, ih _ (Nat.lt_succ_of_le (Nat.div_le_self _ _))]
      have := Nat.mod_add_div n (k + 1)
      simp only; omega

def listsNat (k : Nat) : Same (List (Fin (k + 1))) Nat := ⟨number k, digits k, fun _ => digits_number, fun _ => number_digits⟩

def Same.list (e : Same α β) : Same (List α) (List β) :=
  ⟨List.map e.to, List.map e.of, fun l => by simp [Function.comp_def, e.of_to], fun l => by simp [Function.comp_def, e.to_of]⟩

def bytesFin : Same UInt8 (Fin 256) := ⟨fun b => ⟨b.toNat, b.toNat_lt⟩, fun i => UInt8.ofNat i.val, fun b => by simp, fun i => by
  apply Fin.ext; simp⟩

-- the characters are the numbers below 0x110000, without the 0x800 surrogates
def charNat (c : Char) : Nat := if c.toNat < 0xD800 then c.toNat else c.toNat - 0x800

theorem char_valid (c : Char) : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid

theorem charNat_lt (c : Char) : charNat c < 1112064 := by
  have := char_valid c; unfold charNat; split <;> omega

def natChar (i : Fin 1112064) : Char :=
  if h : i.val < 0xD800 then Char.ofNatAux i.val (.inl h)
  else Char.ofNatAux (i.val + 0x800) (.inr (by omega))

theorem toNat_aux (n : Nat) (h : n.isValidChar) : (Char.ofNatAux n h).toNat = n := rfl

theorem natChar_toNat (i : Fin 1112064) : (natChar i).toNat = if i.val < 0xD800 then i.val else i.val + 0x800 := by
  unfold natChar; split <;> rfl

def charsFin : Same Char (Fin 1112064) :=
  ⟨fun c => ⟨charNat c, charNat_lt c⟩, natChar, fun c => by
    have hv := char_valid c
    apply Char.toNat_inj.1
    rw [natChar_toNat]; simp only [charNat]
    by_cases h : c.toNat < 0xD800
    · simp only [h, ite_true]
    · simp only [h, ite_false]; have : ¬ c.toNat - 0x800 < 0xD800 := by omega
      simp only [this, ite_false]; omega,
   fun i => by
    apply Fin.ext; simp only [charNat, natChar_toNat]
    by_cases h : i.val < 0xD800
    · simp only [h, ite_true]
    · simp only [h, ite_false]; have : ¬ i.val + 0x800 < 0xD800 := by omega
      simp only [this, ite_false]; omega⟩

def stringsChars : Same String (List Char) := ⟨String.toList, String.ofList, fun _ => String.ofList_toList, fun _ => String.toList_ofList⟩

def anyNaming : Same String (List UInt8) :=
  (stringsChars.trans (charsFin.list.trans (listsNat 1112063))).trans (bytesFin.list.trans (listsNat 255)).symm

-- the same map, but with a and b changed places in what it gives
def Same.swap [DecidableEq β] (e : Same α β) (x y : β) : Same α β :=
  let s (b : β) : β := if b = x then y else if b = y then x else b
  have hs b : s (s b) = b := by simp only [s]; split <;> split <;> simp_all
  ⟨fun a => s (e.to a), fun b => e.of (s b), fun a => by simp [hs, e.of_to], fun b => by simp [hs, e.to_of]⟩

-- the UTF-8 bytes of a name
def utf (k : String) : List UInt8 := k.toUTF8.toList

theorem utf_inj (h : utf a = utf b) : a = b := name_inj (congrArg bytes h)

theorem naming (S : List String) : ∃ nm : Same String (List UInt8), ∀ s ∈ S, nm.to s = utf s := by
  induction S with
  | nil => exact ⟨anyNaming, nofun⟩
  | cons s S ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.swap (e.to s) (utf s), fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · simp [Same.swap]
    · by_cases h : t = s
      · subst h; simp [Same.swap]
      · have h1 : e.to t ≠ e.to s := fun h' => h (e.inj h')
        have h2 : e.to t ≠ utf s := fun h' => h (utf_inj ((he t ht).symm.trans h'))
        simp only [Same.swap]; rw [ite_eq_right h1, ite_eq_right h2]; exact he t ht

end Sound
