import Solver.Whole.Edits

-- Cmds
-- ====
--
-- What the bytes of the commands of Whole.lean say to P.Cmds.read and P.Sent.after of protocol.bend: after any
-- first commands, a book in pieces, its holes, any acts, a batch and any pages, the instance is the book after the edits, and
-- the batch is the one that was sent.

open Quan Term

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace Sound

open Supersolver

-- Forms
-- -----

def askedF (k : String) : Term := ctor "Asked" [ctor "Position" [Form.name k, ctor "Claim.Proven" []], ctor "Obey" []]
def questionF (ks : List String) : Term := ctor "Question" [list (ks.map askedF), ctor "Ignore" []]
def batchF (batch : List (List String)) : Term := list (batch.map questionF)
def nothingF : Term := ctor "ImpliedVerdict.Nothing" []

-- Reductions
-- ----------

wvals sentV := Ref "Sent"
wreds! bytes_type := [("all", Ref "Bytes"), ("texts", App Q0 (App Q0 (Ref "List") (Lab "Q2")) (Ref "Bytes"))]
wreds! cmds ["Cmd.read"] := each Forms.list fun t => cl "Cmds.read" [(Q1, t)]
wreds! after ["Sent.next"] := each Forms.list fun t => cl "Sent.after" [(Q1, t), (Q1, Var 9)]
wreds! next_begin := [("bytes", cl "Sent.next" [(Q1, ctor "Sent.bytes" [Var 0]), (Q1, ctor "Cmd.begin" [])]),
  ("book", cl "Sent.next" [(Q1, ctor "Sent.book" [Var 0]), (Q1, ctor "Cmd.begin" [])]),
  ("asked", cl "Sent.next" [(Q1, ctor "Sent.asked" [Var 0, Var 1, Var 2]), (Q1, ctor "Cmd.begin" [])])]
wreds! next_more ["List.append"] := [("bytes", cl "Sent.next" [(Q1, ctor "Sent.bytes" [Var 0]), (Q1, ctor "Cmd.more" [Var 1])])]
wreds! next_open ["compact_3a_Unpack.read"] := [("bytes", cl "Sent.next" [(Q1, ctor "Sent.bytes" [Var 0]), (Q1, ctor "Cmd.open" [Var 1, Var 2])])]
wreds! sent_read := [("Some", cl "Sent.read" [(Q1, ctor "Some" [Var 0]), (Q1, Var 1)])]
-- the commands that leave the instance as it is
def stillC : List (String × Term) := [("more", ctor "Cmd.more" [Var 5]), ("open", ctor "Cmd.open" [Var 5, Var 6]), ("ask", ctor "Cmd.ask" [Var 5, Var 6]),
  ("page", ctor "Cmd.page" [Var 5, Var 6]), ("bad", ctor "Cmd.bad" [])]
wreds! next_book ["Instance.change"] := (("edit", ctor "Cmd.edit" [Var 5]) :: stillC).map fun c => (c.1, cl "Sent.next" [(Q1, ctor "Sent.book" [Var 0]), (Q1, c.2)])
wreds! next_asked ["Instance.change"] := (("edit", ctor "Cmd.edit" [Var 5]) :: stillC).map fun c => (c.1, cl "Sent.next" [(Q1, ctor "Sent.asked" [Var 0, Var 1, Var 2]), (Q1, c.2)])
wreds! cmd_read ["Letter.of", "Byte.to__u32"] := each Forms.list fun t => cl "Cmd.read" [(Q1, t)]
wreds! letter_of ["Bool.pick", "U32.is__eq", "U32.lit73", "U32.lit66", "U32.lit79", "U32.lit69", "U32.lit81", "U32.lit80"] := [("all", cl "Letter.of" [(Q2, Var 0)])]
wreds! lit := [("i", Ref "U32.lit73"), ("b", Ref "U32.lit66"), ("o", Ref "U32.lit79"), ("e", Ref "U32.lit69"), ("q", Ref "U32.lit81"), ("p", Ref "U32.lit80")]
wreds! pick := each Forms.bool fun b => cl "Bool.pick" [(Q0, Var 10), (Q1, b), (Q1, Var 11), (Q1, Var 12)]
wreds! cmd_of ["Open.num", "Num.next", "Edit.read", "Implied.cmd", "Book.read", "Page.num"] :=
  ["i", "b", "o", "e", "q", "p", "no"].map fun l => (l, cl "Cmd.of" [(Q1, ctor ("Letter." ++ l) []), (Q1, Var 0)])
wreds! implied_cmd ["Ask.read", "Book.read", "Implied.read", "Byte.num"] := each Forms.list fun t => cl "Implied.cmd" [(Q1, t)]
wreds! implied_read := [("nothing", cl "Implied.read" [(Q1, cl "Byte.num" [(Q2, byte 0)])])]
private def head (ks v : Term) : Term := ctor "Def" [Var 0, ctor "Term.Enu" [ks], Var 1, v]
wreds! edit_read := [("put", cl "Edit.read" [(Q1, ctor "Some" [list [head (list []) (Var 2), Var 3]])]),
  ("before", cl "Edit.read" [(Q1, ctor "Some" [list [head (list [Var 4]) (Var 2), Var 3]])]), ("drop", cl "Edit.read" [(Q1, ctor "Some" [list [head (list [Var 4]) (Var 2)]])])]
wreds! num_next ["U32.or", "U32.shln", "Byte.to__u32"] :=
  [("four", cl "Num.next" [(Q1, ctor "Con" [Var 0, ctor "Con" [Var 1, ctor "Con" [Var 2, ctor "Con" [Var 3, Var 4]]]])])]
wreds! open_num ["Open.read", "Book.read"] := [("Num", cl "Open.num" [(Q1, ctor "Num" [Var 0, Var 1])])]
wreds! open_read := [("names", cl "Open.read" [(Q1, Var 4), (Q1, ctor "Some" [ctor "Con" [ctor "Def" [Var 0, ctor "Term.Enu" [Var 1], Var 2, Var 3], ctor "Nil" []]])]),
  ("None", cl "Open.read" [(Q1, Var 4), (Q1, ctor "None" [])]), ("Nil", cl "Open.read" [(Q1, Var 4), (Q1, ctor "Some" [ctor "Nil" []])]),
  ("more", cl "Open.read" [(Q1, Var 4), (Q1, ctor "Some" [ctor "Con" [ctor "Def" [Var 0, ctor "Term.Enu" [Var 1], Var 2, Var 3], ctor "Con" [Var 5, Var 6]]])])]
wreds! open_read' := (each Forms.term fun t => cl "Open.read" [(Q1, Var 14), (Q1, ctor "Some" [ctor "Con" [ctor "Def" [Var 10, t, Var 12, Var 13], Var 15]])]).filter (·.1 != "Term.Enu")
wreds! page_num ["Page.one", "Num.next"] := [("Num", cl "Page.num" [(Q1, ctor "Num" [Var 0, Var 1])])]
wreds! page_one ["Page.two", "Num.next"] := [("Num", cl "Page.one" [(Q1, ctor "Num" [Var 0, Var 1]), (Q1, Var 2)])]
wreds! page_two ["Page.three", "Num.next"] := [("Num", cl "Page.two" [(Q1, ctor "Num" [Var 0, Var 1]), (Q1, Var 2), (Q1, Var 3)])]
wreds! page_three ["Page.four", "Num.next"] := [("Num", cl "Page.three" [(Q1, ctor "Num" [Var 0, Var 1]), (Q1, Var 2), (Q1, Var 3), (Q1, Var 4)])]
wreds! page_four := [("Num", cl "Page.four" [(Q1, ctor "Num" [Var 0, Var 1]), (Q1, Var 2), (Q1, Var 3), (Q1, Var 4), (Q1, Var 5)])]
wreds! ask_read ["Batch.read", "Batch.cmd"] := [("Some", cl "Ask.read" [(Q1, ctor "Some" [Var 0]), (Q1, Var 1)]), ("None", cl "Ask.read" [(Q1, ctor "None" []), (Q1, Var 1)])]
wreds! batch_cmd := [("Some", cl "Batch.cmd" [(Q1, ctor "Some" [ctor "Batch" [ctor "Nil" [], Var 0]]), (Q1, ctor "Some" [Var 1])]),
  ("None", cl "Batch.cmd" [(Q1, ctor "None" []), (Q1, Var 1)]), ("Con", cl "Batch.cmd" [(Q1, ctor "Some" [ctor "Batch" [ctor "Con" [Var 2, Var 3], Var 0]]), (Q1, Var 1)]),
  ("Nil", cl "Batch.cmd" [(Q1, ctor "Some" [ctor "Batch" [ctor "Nil" [], Var 0]]), (Q1, ctor "None" [])])]
wvals numV := Ref "Num"
wvals batchV := Ref "Batch"
def listT (A : Term) : Term := App Q0 (App Q0 (Ref "List") (Lab "Q2")) A
def maybeT (q : String) (A : Term) : Term := App Q0 (App Q0 (Ref "Maybe") (Lab q)) A
wvals maybeDefsV := maybeT "Q1" (listT (Ref "Def"))
wvals maybeBatchV := maybeT "Q2" (Ref "Batch")
wvals maybeImpliedV := maybeT "Q2" (Ref "ImpliedVerdict")
wvals askedV := listT (Ref "Asked")
wreds! batch_read ["Batch.ask", "Batch.close"] := [("Nil", cl "Batch.read" [(Q1, ctor "Nil" [])]),
  ("close", cl "Batch.read" [(Q1, ctor "Con" [ctor "Def" [Var 0, ctor "Term.Enu" [list [list [byte 0]]], Var 1, Var 2], Var 3])]),
  ("ask", cl "Batch.read" [(Q1, ctor "Con" [ctor "Def" [Var 0, ctor "Term.Enu" [list [list [byte 0], list [byte 1]]], Var 1, Var 2], Var 3])])]
wreds! batch_ask := [("Some", cl "Batch.ask" [(Q1, Var 0), (Q1, ctor "Some" [Var 1]), (Q1, ctor "Some" [Var 2]), (Q1, ctor "Some" [ctor "Batch" [Var 3, Var 4]])])]
wreds! batch_close := [("Some", cl "Batch.close" [(Q1, ctor "Some" [Var 0]), (Q1, ctor "Some" [ctor "Batch" [Var 1, Var 2]])])]

variable {B : Book} [Whole B]

-- Reading a command
-- -----------------

def readQ (B : Book) (c : List UInt8) : Qt B := ⟪"Cmd.read" Q1 (mk B (bytes c))⟫

-- a number is some number, whatever its four bytes are
theorem num_some : ∃ x : Qt B, ⟪"Num.next" Q1 (mk B (bytes (four v ++ rest)))⟫ = qCtor "Num" [x, mk B (bytes rest)] :=
  ⟨_, num_next.four (mk B (byte (UInt8.ofNat (v / 2 ^ 24)))) (mk B (byte (UInt8.ofNat (v / 2 ^ 16)))) (mk B (byte (UInt8.ofNat (v / 2 ^ 8))))
    (mk B (byte (UInt8.ofNat v))) (mk B (bytes rest))⟩

theorem book_read (hr : Contains B reader) : ⟪"Book.read" Q1 (mk B (bytes (write bk)))⟫ = mk B (Form.some (Form.defs bk.defs)) :=
  mk_eq.2 ⟨_, (read_write hr).pars (Code.lv (B := B)).1, .refl⟩

-- the letter of a command
theorem letter_q {c : UInt8} {v : Nat} {t : Term} (h : mk B t = mk B (Ops.u32 v)) (hv : v < 256) :
    ⟪"U32.is__eq" Q1 (⟪"Byte.to__u32" Q1 (mk B (byte c))⟫) Q1 (mk B t)⟫ = mk B (Form.bool (c == UInt8.ofNat v)) := by rw [h]; exact is_letter hv

def letterQ (B : Book) (c : UInt8) : Qt B := ⟪"Letter.of" Q2 (⟪"Byte.to__u32" Q1 (mk B (byte c))⟫)⟫

def letterF (c : UInt8) : Term :=
  if c = 73 then ctor "Letter.i" [] else if c = 66 then ctor "Letter.b" [] else if c = 79 then ctor "Letter.o" [] else
    if c = 69 then ctor "Letter.e" [] else if c = 81 then ctor "Letter.q" [] else if c = 80 then ctor "Letter.p" [] else ctor "Letter.no" []

theorem letter_of_q {c : UInt8} : letterQ B c = mk B (letterF c) := by
  have p {A x y : Qt B} {v : UInt8} : ⟪"Bool.pick" Q0 A Q1 (mk B (Form.bool (c == v))) Q1 x Q1 y⟫ = if c = v then x else y := by
    by_cases h : c = v
    · rw [ite_eq_left h, beq_iff_eq.2 h]; exact pick.True _ _ _
    · rw [ite_eq_right h, beq_false_of_ne h]; exact pick.False _ _ _
  refine (letter_of.all _).trans ?_
  rw [letter_q (v := 73) lit.i (by omega), letter_q (v := 66) lit.b (by omega), letter_q (v := 79) lit.o (by omega), letter_q (v := 69) lit.e (by omega),
    letter_q (v := 81) lit.q (by omega), letter_q (v := 80) lit.p (by omega), p, p, p, p, p, p]
  unfold letterF
  repeat' split
  all_goals first | rfl | (exfalso; simp_all)

theorem read_con {c : UInt8} {bs : List UInt8} : readQ B (c :: bs) = ⟪"Cmd.of" Q1 (mk B (letterF c)) Q1 (mk B (bytes bs))⟫ := by
  refine (cmd_read.Con (mk B (byte c)) (mk B (bytes bs))).trans ?_
  rw [show ⟪"Letter.of" Q2 (⟪"Byte.to__u32" Q1 (mk B (byte c))⟫)⟫ = letterQ B c from rfl, letter_of_q]

theorem read_begin : readQ B beginBook = qCtor "Cmd.begin" [] := read_con.trans (cmd_of.i (mk B (bytes [])))
theorem read_more : readQ B (moreBook bs) = qCtor "Cmd.more" [mk B (bytes bs)] := read_con.trans (cmd_of.b (mk B (bytes bs)))

theorem read_open (hr : Contains B reader) : ∃ x, readQ B (openBook fuel holes) = qCtor "Cmd.open" [x, mk B (namesT' holes)] := by
  let b := Book.of [⟨"", Enu holes, Efq, false⟩]
  obtain ⟨x, hx⟩ := num_some (B := B) (v := fuel) (rest := write b)
  refine ⟨x, (read_con.trans (cmd_of.o (mk B (bytes (four fuel ++ write b))))).trans ?_⟩
  rw [hx]
  refine (open_num.Num x (mk B (bytes (write b)))).trans ?_
  rw [book_read hr]
  exact open_read.names (mk B (Form.name "")) (mk B (namesT' holes)) (mk B (Form.term Efq)) (mk B (Form.bool false)) x

theorem read_page : ∃ x y, readQ B (askPage f a n m l) = qCtor "Cmd.page" [x, y] := by
  obtain ⟨x1, h1⟩ := num_some (B := B) (v := f) (rest := four a ++ (four n ++ (four m ++ four l)))
  obtain ⟨x2, h2⟩ := num_some (B := B) (v := a) (rest := four n ++ (four m ++ four l))
  obtain ⟨x3, h3⟩ := num_some (B := B) (v := n) (rest := four m ++ four l)
  obtain ⟨x4, h4⟩ := num_some (B := B) (v := m) (rest := four l)
  obtain ⟨x5, h5⟩ := num_some (B := B) (v := l) (rest := [])
  rw [List.append_nil] at h5
  have e : askPage f a n m l = 80 :: (four f ++ (four a ++ (four n ++ (four m ++ four l)))) := by simp [askPage]
  refine ⟨x1, qCtor "Limits" [x2, x3, x4, x5], (congrArg (readQ B) e).trans ((read_con.trans (cmd_of.p (mk B (bytes (four f ++ (four a ++ (four n ++ (four m ++ four l)))))))).trans ?_)⟩
  rw [h1]; refine (page_num.Num _ _).trans ?_
  rw [h2]; refine (page_one.Num _ _ _).trans ?_
  rw [h3]; refine (page_two.Num _ _ _ _).trans ?_
  rw [h4]; refine (page_three.Num _ _ _ _ _).trans ?_
  rw [h5]; exact page_four.Num _ _ _ _ _ _

-- The batch
-- ---------

theorem name_zero : Form.name (byteName 0) = list [byte 0] :=
  Gives.name_bytes (cs := [Char.ofNat 0]) (bs := [0]) (by decide) (by decide)
theorem name_one : Form.name (byteName 1) = list [byte 1] :=
  Gives.name_bytes (cs := [Char.ofNat 1]) (bs := [1]) (by decide) (by decide)

def batchQ (asked qs : Qt B) : Qt B := qCtor "Some" [qCtor "Batch" [asked, qs]]

theorem batch_names {rest : List Def} {qs : Qt B} (h : ⟪"Batch.read" Q1 (mk B (Form.defs rest))⟫ = batchQ (mk B (list [])) qs) : ∀ {ks : List String},
    ⟪"Batch.read" Q1 (mk B (Form.defs (ks.map (fun k => (⟨k, Enu [byteName 0, byteName 1], Efq, false⟩ : Def)) ++ rest)))⟫ =
      batchQ (mk B (list (ks.map askedF))) qs
  | [] => h
  | k :: ks => by
    let more := ks.map (fun k => (⟨k, Enu [byteName 0, byteName 1], Efq, false⟩ : Def)) ++ rest
    have e : Form.defs (⟨k, Enu [byteName 0, byteName 1], Efq, false⟩ :: more) =
        ctor "Con" [ctor "Def" [Form.name k, ctor "Term.Enu" [list [list [byte 0], list [byte 1]]], Form.term Efq, Form.bool false], Form.defs more] := by
      simp only [Form.defs, List.map, Form.defn, Form.term, list, name_zero, name_one]
    refine (congrArg (fun t => ⟪"Batch.read" Q1 (mk B t)⟫) e).trans ?_
    refine (batch_read.ask (mk B (Form.name k)) (mk B (Form.term Efq)) (mk B (Form.bool false)) (mk B (Form.defs more))).trans ?_
    rw [batch_names h]
    exact batch_ask.Some (mk B (Form.name k)) (mk B (ctor "Claim.Proven" [])) (mk B (ctor "Obey" [])) (mk B (list (ks.map askedF))) qs

theorem batch_q : ∀ {batch : List (List String)}, ⟪"Batch.read" Q1 (mk B (Form.defs (batch.flatMap askNames)))⟫ = batchQ (mk B (list [])) (mk B (batchF batch))
  | [] => batch_read.Nil
  | ks :: batch => by
    let more := ks.map (fun k => (⟨k, Enu [byteName 0, byteName 1], Efq, false⟩ : Def)) ++ batch.flatMap askNames
    have e : Form.defs ((ks :: batch).flatMap askNames) =
        ctor "Con" [ctor "Def" [Form.name "", ctor "Term.Enu" [list [list [byte 0]]], Form.term Efq, Form.bool false], Form.defs more] := by
      simp only [List.flatMap_cons, askNames, List.cons_append, Form.defs, List.map, Form.defn, Form.term, list, name_zero, more]
    refine (congrArg (fun t => ⟪"Batch.read" Q1 (mk B t)⟫) e).trans ?_
    refine (batch_read.close (mk B (Form.name "")) (mk B (Form.term Efq)) (mk B (Form.bool false)) (mk B (Form.defs more))).trans ?_
    rw [batch_names batch_q]
    exact batch_close.Some (mk B (ctor "Ignore" [])) (mk B (list (ks.map askedF))) (mk B (batchF batch))

theorem read_ask (hr : Contains B reader) : readQ B (askBatch batch) = qCtor "Cmd.ask" [mk B (batchF batch), mk B nothingF] := by
  refine (read_con.trans (cmd_of.q (mk B (bytes (0 :: write (Book.of (batch.flatMap askNames))))))).trans ?_
  refine (implied_cmd.Con (mk B (byte 0)) (mk B (bytes (write (Book.of (batch.flatMap askNames)))))).trans ?_
  rw [book_read hr, show ⟪"Implied.read" Q1 (⟪"Byte.num" Q2 (mk B (byte 0))⟫)⟫ = mk B (ctor "Some" [nothingF]) from implied_read.nothing]
  refine (ask_read.Some (mk B (Form.defs (batch.flatMap askNames))) (mk B (ctor "Some" [nothingF]))).trans ?_
  rw [batch_q]
  exact batch_cmd.Some (mk B (batchF batch)) (mk B nothingF)

-- Commands that leave the instance as it is
-- -----------------------------------------

omit [Whole B] in
theorem Val.has (h : Val v (mk B T)) : _root_.Has B v T := ⟨h.closed, h.live, h.at⟩

-- a closed, live term of a type is, up to conversion, a value of it
theorem val_mk [Code B] (h : _root_.Has B t T) : ∃ v, Val v (mk B T) ∧ mk B t = mk B v := by
  obtain ⟨v, hv, h', _, p⟩ := h.value ⟨Code.wt, Code.lv⟩
  exact ⟨v, ⟨hv, h'.closed, h'.live, _, h'.typed, rfl⟩, mk_eq.2 ⟨_, p, .refl⟩⟩

theorem has_app {q : Quan} (hf : _root_.Has B f (All q A C)) (hx : _root_.Has B x A) : _root_.Has B (App q f x) (inst C x) :=
  ⟨fun s => by rw [sub, hf.closed, hx.closed], live_app.2 ⟨hf.live, fun _ => hx.live⟩, .app hf.typed hx.typed⟩

theorem whole_ref (d : Def) (h : d ∈ wholeVersion := by simp [wholeVersion]) : _root_.Has B (Ref d.k) d.T := Has.ref (Whole.whole d h)


def Still (x : Qt B) : Prop :=
  (∃ a, x = qCtor "Cmd.more" [a]) ∨ (∃ a b, x = qCtor "Cmd.open" [a, b]) ∨ (∃ a b, x = qCtor "Cmd.ask" [a, b]) ∨ (∃ a b, x = qCtor "Cmd.page" [a, b]) ∨
    x = qCtor "Cmd.bad" []

theorem still_bad {x : Qt B} (h : x = qCtor (B := B) "Cmd.bad" []) : Still x := .inr (.inr (.inr (.inr h)))

abbrev bytesT : Term := listT (App Q1 (Ref "Word") (Form.nat 8))

theorem val_bytesT (bs : List UInt8) : Val (bytes bs) (mk B bytesT) :=
  ⟨plain_bytes.value, plain_bytes.closed, plain_bytes.live, listBytes, typed_bytes types_of (Code.lv (B := B)).1, rfl⟩
theorem val_byte8 (c : UInt8) : Val (byte c) (mk B (App Q1 (Ref "Word") (Form.nat 8))) :=
  ⟨plain_bits.value, plain_bits.closed, plain_bits.live, _, typed_bits types_of (Code.lv (B := B)).1, rfl⟩

theorem num_val {x : Term} (h : Val x (mk B bytesT)) : ∃ a b, ⟪"Num.next" Q1 (mk B x)⟫ = qCtor "Num" [a, mk B b] ∧ Val b (mk B bytesT) := by
  obtain ⟨v, hv, e⟩ := val_mk (has_app (whole_ref «wholeVersion.Num.next») h.has)
  have hv := (numV.iff (l := [])).1 hv
  simp only [numV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at hv
  obtain ⟨_, rfl, a, _, rfl, _, b, _, rfl, hb, rfl⟩ := hv
  exact ⟨mk B a, b, e, hb⟩

theorem book_val' (nm : Naming) {x : Term} (h : Val x (mk B bytesT)) :
    ⟪"Book.read" Q1 (mk B x)⟫ = qCtor "None" [] ∨ ∃ ds, ⟪"Book.read" Q1 (mk B x)⟫ = qCtor "Some" [mk B (defsF nm ds)] := by
  obtain ⟨v, hv, e⟩ := val_mk (has_app (whole_ref «wholeVersion.Book.read») h.has)
  have hv := (maybeDefsV.iff (l := [])).1 hv
  simp only [maybeDefsV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at hv
  rcases hv with ⟨_, rfl, rfl⟩ | ⟨_, rfl, a, _, rfl, ha, rfl⟩
  · exact .inl e
  · obtain ⟨ds, rfl⟩ := (val_defs nm).1 ha
    exact .inr ⟨ds, e⟩

theorem open_still (nm : Naming) {x : Term} (h : Val x (mk B bytesT)) : Still (⟪"Open.num" Q1 (⟪"Num.next" Q1 (mk B x)⟫)⟫) := by
  obtain ⟨a, b, e, hb⟩ := num_val h
  rw [e, show ⟪"Open.num" Q1 (qCtor "Num" [a, mk B b])⟫ = _ from open_num.Num a (mk B b)]
  rcases book_val' nm hb with e | ⟨ds, e⟩ <;> rw [e]
  · exact still_bad (open_read.None a)
  · match ds with
    | [] => exact still_bad (open_read.Nil a)
    | ⟨k, T, v, o⟩ :: ds =>
      by_cases ht : ∃ ks, T = Enu ks
      · obtain ⟨ks, rfl⟩ := ht
        match ds with
        | [] => exact .inr (.inl ⟨a, _, open_read.names (mk B (nameF nm k)) (mk B (namesF nm ks)) (mk B (termF nm v)) (mk B (Form.bool o)) a⟩)
        | d :: ds => exact still_bad (open_read.more (mk B (nameF nm k)) (mk B (namesF nm ks)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defF nm d)) (mk B (defsF nm ds)))
      · refine still_bad ?_
        cases T
        case Enu ks => exact absurd ⟨ks, rfl⟩ ht
        case Var i => exact open_read'.«Term.Var» (mk B (Form.nat i)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Ref j => exact open_read'.«Term.Ref» (mk B (nameF nm j)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Ann x t => exact open_read'.«Term.Ann» (mk B (termF nm x)) (mk B (termF nm t)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Let q x f => exact open_read'.«Term.Let» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm f)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Typ q => exact open_read'.«Term.Typ» (mk B (termF nm q)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Min x y => exact open_read'.«Term.Min» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case All q x y => exact open_read'.«Term.All» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case App q x y => exact open_read'.«Term.App» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Sig q x y => exact open_read'.«Term.Sig» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Tup q x y => exact open_read'.«Term.Tup» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Lam q x => exact open_read'.«Term.Lam» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Prj x => exact open_read'.«Term.Prj» (mk B (termF nm x)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Lab j => exact open_read'.«Term.Lab» (mk B (nameF nm j)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Mat j x y => exact open_read'.«Term.Mat» (mk B (nameF nm j)) (mk B (termF nm x)) (mk B (termF nm y)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Efq => exact open_read'.«Term.Efq» (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Eql x y z => exact open_read'.«Term.Eql» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Rfl => exact open_read'.«Term.Rfl» (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))
        case Rwt x y z => exact open_read'.«Term.Rwt» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) (mk B (nameF nm k)) (mk B (termF nm v)) (mk B (Form.bool o)) a (mk B (defsF nm ds))

theorem page_still {x : Term} (h : Val x (mk B bytesT)) : Still (⟪"Page.num" Q1 (⟪"Num.next" Q1 (mk B x)⟫)⟫) := by
  obtain ⟨a1, b1, e1, h1⟩ := num_val h
  obtain ⟨a2, b2, e2, h2⟩ := num_val h1
  obtain ⟨a3, b3, e3, h3⟩ := num_val h2
  obtain ⟨a4, b4, e4, h4⟩ := num_val h3
  obtain ⟨a5, b5, e5, h5⟩ := num_val h4
  refine .inr (.inr (.inr (.inl ⟨a1, qCtor "Limits" [a2, a3, a4, a5], ?_⟩)))
  rw [e1]; refine (page_num.Num _ _).trans ?_
  rw [e2]; refine (page_one.Num _ _ _).trans ?_
  rw [e3]; refine (page_two.Num _ _ _ _).trans ?_
  rw [e4]; refine (page_three.Num _ _ _ _ _).trans ?_
  rw [e5]; exact page_four.Num _ _ _ _ _ _

theorem ask_still (nm : Naming) {c : UInt8} {bs : List UInt8} : Still (⟪"Ask.read" Q1 (⟪"Book.read" Q1 (mk B (bytes bs))⟫) Q1 (⟪"Implied.read" Q1 (⟪"Byte.num" Q2 (mk B (byte c))⟫)⟫)⟫) := by
  rcases book_val' (B := B) nm (val_bytesT bs) with e | ⟨ds, e⟩ <;> rw [e]
  · exact still_bad (ask_read.None (⟪"Implied.read" Q1 (⟪"Byte.num" Q2 (mk B (byte c))⟫)⟫))
  · refine (ask_read.Some (mk B (defsF nm ds)) (⟪"Implied.read" Q1 (⟪"Byte.num" Q2 (mk B (byte c))⟫)⟫)) ▸ ?_
    obtain ⟨v, hv, e⟩ := val_mk (has_app (whole_ref «wholeVersion.Batch.read») ((val_defs (B := B) (l := []) nm).2 ⟨ds, rfl⟩).has)
    obtain ⟨w, hw, e'⟩ := val_mk (has_app (whole_ref «wholeVersion.Implied.read») (has_app (whole_ref «wholeVersion.Byte.num») (val_byte8 (B := B) c).has))
    rw [show ⟪"Batch.read" Q1 (mk B (defsF nm ds))⟫ = _ from e, show ⟪"Implied.read" Q1 (⟪"Byte.num" Q2 (mk B (byte c))⟫)⟫ = _ from e']
    have hv := (maybeBatchV.iff (l := [])).1 hv
    simp only [maybeBatchV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at hv
    rcases hv with ⟨_, rfl, rfl⟩ | ⟨_, rfl, a, _, rfl, ha, rfl⟩
    · exact still_bad (batch_cmd.None _)
    · have ha := (batchV.iff (l := [])).1 ha
      simp only [batchV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at ha
      obtain ⟨_, rfl, x, _, rfl, hx, q, _, rfl, _, rfl⟩ := ha
      have hx := (askedV.iff (l := [])).1 hx
      simp only [askedV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at hx
      rcases hx with ⟨_, rfl, rfl⟩ | ⟨_, rfl, y, _, rfl, _, z, _, rfl, _, rfl⟩
      · have hw := (maybeImpliedV.iff (l := [])).1 hw
        simp only [maybeImpliedV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at hw
        rcases hw with ⟨_, rfl, rfl⟩ | ⟨_, rfl, u, _, rfl, _, rfl⟩
        · exact still_bad (batch_cmd.Nil (mk B q))
        · exact .inr (.inr (.inl ⟨_, _, batch_cmd.Some (mk B q) (mk B u)⟩))
      · exact still_bad (batch_cmd.Con (mk B q) (mk B w) (mk B y) (mk B z))

-- a command whose first letter is not I and not E
theorem read_still (nm : Naming) {c : List UInt8} (h : c.head? ≠ some 73 ∧ c.head? ≠ some 69) : Still (readQ B c) := by
  match c with
  | [] => exact still_bad cmd_read.Nil
  | c :: bs =>
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
    rw [read_con]; unfold letterF
    rw [ite_eq_right h.1]
    split
    · exact .inl ⟨_, cmd_of.b _⟩
    split
    · exact (cmd_of.o (mk B (bytes bs))) ▸ open_still nm (val_bytesT bs)
    rw [ite_eq_right h.2]
    split
    · refine (cmd_of.q (mk B (bytes bs))) ▸ ?_
      match bs with
      | [] => exact still_bad implied_cmd.Nil
      | b :: bs => exact (implied_cmd.Con (mk B (byte b)) (mk B (bytes bs))) ▸ ask_still nm
    split
    · exact (cmd_of.p (mk B (bytes bs))) ▸ page_still (val_bytesT bs)
    · exact still_bad (cmd_of.no _)

-- Edits
-- -----

theorem read_edit (hr : Contains B reader) {e : Edit} : readQ B e.bytes = qCtor "Cmd.edit" [mk B (changeF e)] := by
  cases e with
  | put d o =>
    refine (read_con.trans (cmd_of.e _)).trans ?_
    rw [book_read hr]
    exact edit_read.put (mk B (Form.name "")) (mk B (Form.term Efq)) (mk B (Form.bool o)) (mk B (Form.defn d))
  | before d k o =>
    refine (read_con.trans (cmd_of.e _)).trans ?_
    rw [book_read hr]
    exact edit_read.before (mk B (Form.name "")) (mk B (Form.term Efq)) (mk B (Form.bool o)) (mk B (Form.defn d)) (mk B (Form.name k))
  | drop k =>
    refine (read_con.trans (cmd_of.e _)).trans ?_
    rw [book_read hr]
    exact edit_read.drop (mk B (Form.name "")) (mk B (Form.term Efq)) (mk B (Form.bool false)) (mk B (Form.name k))

-- the instance i was sent, and maybe a batch after it
def St (i x : Qt B) : Prop := x = qCtor "Sent.book" [i] ∨ ∃ b v, x = qCtor "Sent.asked" [i, b, v]

theorem still_next {i x c : Qt B} (hc : Still c) (h : St i x) : St i (⟪"Sent.next" Q1 x Q1 c⟫) := by
  rcases h with rfl | ⟨b, v, rfl⟩ <;> rcases hc with ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩ | rfl
  · exact .inl (next_book.more _ _)
  · exact .inl (next_book.open _ _ _)
  · exact .inr ⟨_, _, next_book.ask _ _ _⟩
  · exact .inl (next_book.page _ _ _)
  · exact .inl (next_book.bad _)
  · exact .inr ⟨_, _, next_asked.more _ _ _ _⟩
  · exact .inr ⟨_, _, next_asked.open _ _ _ _ _⟩
  · exact .inr ⟨_, _, next_asked.ask i b v p q⟩
  · exact .inr ⟨_, _, next_asked.page _ _ _ _ _⟩
  · exact .inr ⟨_, _, next_asked.bad _ _ _⟩

-- Act.on follows Sent.next
theorem act_next {s : Qt B} (hr : Contains B reader) (nm : Naming) {a : Act} {x : List Def × List String} (h : St (mk B (instF x.1 x.2)) s) :
    St (mk B (instF (a.on x).1 (a.on x).2)) (⟪"Sent.next" Q1 s Q1 (readQ B a.bytes)⟫) := by
  cases a with
  | other c hc => exact still_next (read_still nm hc) h
  | edit e =>
    rw [show Act.bytes (.edit e) = e.bytes from rfl, read_edit hr]
    refine .inl ?_
    rw [show mk B (instF (Act.on x (.edit e)).1 (Act.on x (.edit e)).2) = _ from change_q.symm]
    rcases h with rfl | ⟨b, v, rfl⟩
    · exact next_book.edit _ _
    · exact next_asked.edit _ _ _ _

theorem ask_next {i x b v : Qt B} (h : St i x) : ⟪"Sent.next" Q1 x Q1 (qCtor "Cmd.ask" [b, v])⟫ = qCtor "Sent.asked" [i, b, v] := by
  rcases h with rfl | ⟨b', v', rfl⟩
  · exact next_book.ask _ _ _
  · exact next_asked.ask i b' v' b v

-- What was sent
-- -------------

def afterQ (cs : List (List UInt8)) (x : Qt B) : Qt B := ⟪"Sent.after" Q1 ⟪"Cmds.read" Q1 (mk B (Form.texts cs))⟫ Q1 x⟫

theorem after_nil {x : Qt B} : afterQ [] x = x := (congrArg (fun y => ⟪"Sent.after" Q1 y Q1 x⟫) cmds.Nil).trans (after.Nil x)
theorem after_cons {x : Qt B} : afterQ (c :: cs) x = afterQ cs (⟪"Sent.next" Q1 x Q1 (readQ B c)⟫) :=
  (congrArg (fun y => ⟪"Sent.after" Q1 y Q1 x⟫) (cmds.Con (mk B (bytes c)) (mk B (Form.texts cs)))).trans (after.Con _ _ x)
theorem after_append : ∀ {xs bs : List (List UInt8)} {x : Qt B}, afterQ (xs ++ bs) x = afterQ bs (afterQ xs x)
  | [], _, _ => by rw [after_nil]; rfl
  | _ :: _, _, _ => by rw [List.cons_append, after_cons, after_cons, after_append]

theorem has_cmds : _root_.Has B (Form.texts cs) (App Q0 (App Q0 (Ref "List") (Lab "Q2")) (Ref "Bytes")) :=
  (has_texts types_of (Code.lv (B := B)).1).at (mk_eq.1 bytes_type.texts.symm)

-- the state after any commands
theorem after_val (cs : List (List UInt8)) : ∃ v, Val v (mk B (Ref "Sent")) ∧ afterQ cs (mk B (ctor "Sent.bytes" [bytes []])) = mk B v := by
  have hx : Val (ctor "Sent.bytes" [bytes []]) (mk B (Ref "Sent")) := by
    refine (sentV.iff (l := [])).2 ?_
    simp only [sentV.arms, arms_cons, arms_nil, fields_val, fields_end]
    exact .inl ⟨_, rfl, _, _, rfl, (val_bytesT []).to bytes_type.all.symm, rfl⟩
  exact val_mk (has_app (has_app (whole_ref «wholeVersion.Sent.after») (has_app (whole_ref «wholeVersion.Cmds.read») has_cmds)) hx.has)

def sentBytes (bs : List UInt8) : Qt B := qCtor "Sent.bytes" [mk B (bytes bs)]

theorem begin_q (h : Val v (mk B (Ref "Sent"))) : ⟪"Sent.next" Q1 (mk B v) Q1 (readQ B beginBook)⟫ = sentBytes [] := by
  rw [read_begin]
  have h := (sentV.iff (l := [])).1 h
  simp only [sentV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at h
  rcases h with ⟨_, rfl, a, _, rfl, _, rfl⟩ | ⟨_, rfl, a, _, rfl, _, rfl⟩ | ⟨_, rfl, a, _, rfl, _, b, _, rfl, _, c, _, rfl, _, rfl⟩
  · exact next_begin.bytes (mk B a)
  · exact next_begin.book (mk B a)
  · exact next_begin.asked (mk B a) (mk B b) (mk B c)

theorem pieces_q : ∀ {pieces : List (List UInt8)} {bs}, afterQ (pieces.map moreBook) (sentBytes (B := B) bs) = sentBytes (bs ++ pieces.flatten)
  | [], bs => by rw [List.flatten_nil, List.append_nil]; exact after_nil
  | p :: ps, bs => by
    rw [List.map_cons, after_cons, read_more]
    have : ⟪"Sent.next" Q1 (sentBytes (B := B) bs) Q1 (qCtor "Cmd.more" [mk B (bytes p)])⟫ = sentBytes (bs ++ p) := by
      refine (next_more.bytes (mk B (bytes bs)) (mk B (bytes p))).trans ?_
      have e := names_append (A := mk B word8) (xs := bs.map byte) (ys := p.map byte)
      rw [← List.map_append] at e
      exact congrArg (fun x => qCtor "Sent.bytes" [x]) e
    rw [this, pieces_q, List.flatten_cons, List.append_assoc]

def askedQ (B : Book) (ds : List Def) (holes : List String) (batch : List (List String)) : Qt B :=
  qCtor "Sent.asked" [mk B (instF ds holes), mk B (batchF batch), mk B nothingF]

theorem pages_q : ∀ {pages : List (List UInt8)}, (∀ c ∈ pages, ∃ f a n m l, c = askPage f a n m l) → afterQ pages (askedQ B ds holes batch) = askedQ B ds holes batch
  | [], _ => after_nil
  | c :: cs, h => by
    obtain ⟨f, a, n, m, l, rfl⟩ := h c (.head _)
    obtain ⟨y, z, e⟩ := read_page (B := B) (f := f) (a := a) (n := n) (m := m) (l := l)
    rw [after_cons, e]
    refine (congrArg (afterQ cs) (next_asked.page (mk B (instF ds holes)) (mk B (batchF batch)) (mk B nothingF) y z)).trans ?_
    exact pages_q fun c hc => h c (.tail _ hc)

theorem acts_q (hr : Contains B reader) (nm : Naming) : ∀ {acts : List Act} {x : List Def × List String} {s : Qt B}, St (mk B (instF x.1 x.2)) s →
    St (mk B (instF (acts.foldl Act.on x).1 (acts.foldl Act.on x).2)) (afterQ (acts.map Act.bytes) s)
  | [], _, _, h => by rw [List.map_nil, after_nil]; exact h
  | a :: acts, _, _, h => by rw [List.map_cons, after_cons, List.foldl_cons]; exact acts_q hr nm (act_next hr nm h)

-- the instance and the batch that the commands before a page gave
theorem sent_q {sent : Book} {first pieces pages : List (List UInt8)} {acts : List Act} {ds : List Def} {holes sentHoles : List String} (hr : Contains B reader)
    (hb : ⟪"compact_3a_Unpack.read" Q1 (mk B (bytes pieces.flatten))⟫ = mk B (Form.some (Form.defs sent.defs))) (ha : acts.foldl Act.on (sent.defs, sentHoles) = (ds, holes))
    (hp : ∀ c ∈ pages, ∃ f a n m l, c = askPage f a n m l) :
    afterQ (first ++ beginBook :: pieces.map moreBook ++ openBook fuel sentHoles :: acts.map Act.bytes ++ askBatch batch :: pages) (mk B (ctor "Sent.bytes" [bytes []])) =
      askedQ B ds holes batch := by
  obtain ⟨v, hv, e⟩ := after_val (B := B) first
  obtain ⟨nm, _, _⟩ := name_all []
  rw [after_append, after_append, after_append, e, after_cons (c := beginBook), begin_q hv, pieces_q, List.nil_append,
    after_cons (c := askBatch batch), after_cons (c := openBook fuel sentHoles)]
  obtain ⟨x, e⟩ := read_open (B := B) (fuel := fuel) (holes := sentHoles) hr
  have e1 : ⟪"Sent.next" Q1 (sentBytes (B := B) pieces.flatten) Q1 (readQ B (openBook fuel sentHoles))⟫ = qCtor "Sent.book" [mk B (instF sent.defs sentHoles)] := by
    rw [e]
    refine (next_open.bytes (mk B (bytes pieces.flatten)) x (mk B (namesT' sentHoles))).trans ?_
    rw [hb]
    exact sent_read.Some (mk B (Form.defs sent.defs)) (mk B (namesT' sentHoles))
  have h := acts_q hr nm (x := (sent.defs, sentHoles)) (acts := acts) (s := _) (.inl e1)
  rw [ha] at h
  rw [read_ask hr, ask_next h]
  exact pages_q hp

-- The table of a book
-- -------------------

omit [Whole B] in
-- a book is its defs: the table is what Book.of makes of them
theorem book_eq : ∀ {b c : Book}, b.defs = c.defs → b = c
  | ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, h => by cases h; rfl

end Sound
