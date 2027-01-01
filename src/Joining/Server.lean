import Joining.Work
import Joining.SelfHost

-- Server
-- ======
--
-- The compile server that runs: bin/seed.wasm writes a module for the program of src/server.bend, and a host runs it as a
-- session. The laws of Session/Server/spec.bend are about the server's code in the book of src/main.bend, which --verdict
-- accepts. The program's own book needs no verdict: its defs are those of main.bend's book (Server.missing, which
-- src/Joining/scripts/Trusted.lean checks). So what a host gets from the running server is what the laws say
-- (trusted_server): the model of WASM runs the module as the program (wasm_is_right), this run is one of the program in Lean
-- (Turns.lean), and so one of the server's code in main.bend's book, whose replies are Server.replies.

open Quan Term Protocol

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

-- how many requests it takes, U32.to_nat(4294967295), and the fuel of its optimizer, which is that of the compiler
def serverTurns : Term := App Q1 (Ref "U32.to__nat") (Ref "U32.lit4294967295")
def serverFuel : Term := Ref "Targets_2f_Wasm_2f_impl_3a_Compiler.fuel"

namespace Server

variable {B S : Book}

-- The program
-- -----------
--
-- The program's defs are those of main.bend's book, but some have another name there. A session asks its host with a
-- constructor whose name is Do, so the program has the type of its sessions for itself. And `bend -o` makes a copy of a def
-- for each function that it is given with ~, and numbers the copies in the order in which it meets them; the proofs in
-- main.bend's book make copies of their own. So Server.names finds the name in main.bend's book of each name of the program,
-- and Names.wrong checks what it finds.

-- the renaming that swaps the two names of each pair of ps
def swap (ps : List (String × String)) (s : String) : String :=
  match ps.find? (·.1 == s) with
  | some p => p.2
  | none => match ps.find? (·.2 == s) with
    | some p => p.1
    | none => s

-- names that are the same in both books: those of quantities, bytes and lists, main, and what main gives to the session
def kept : List String :=
  QS ++ ["main", "()", "Con", "Nil", "WCon", "WNil", "True", "False", "U32.to__nat", "U32.lit4294967295", "Session_2f_Server_2f_impl_3a_Server.open",
    "Compiler_2f_Build_2f_impl_3a_Own", "Targets_2f_Wasm_2f_impl_3a_Compiler.fuel"]

-- whether swap ps gives each name back when it is done twice, and leaves those of kept
def swaps (ps : List (String × String)) : Bool :=
  (ps.map (·.1) ++ ps.map (·.2)).all (fun s => swap ps (swap ps s) == s) && kept.all fun s => swap ps s == s

theorem swap_kept (h : swaps ps = true) (m : s ∈ kept) : swap ps s = s := by
  simp only [swaps, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2 s m

theorem swap_ok (h : swaps ps = true) : Rename.Ok (swap ps) where
  inv s := by
    by_cases m : s ∈ ps.map (·.1) ++ ps.map (·.2)
    · simp only [swaps, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      exact h.1 s m
    · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at m
      have h1 : ps.find? (·.1 == s) = none := List.find?_eq_none.2 fun p hp => by simpa using m.1 p hp
      have h2 : ps.find? (·.2 == s) = none := List.find?_eq_none.2 fun p hp => by simpa using m.2 p hp
      simp [swap, h1, h2]
  qs s m := swap_kept h (List.mem_append_left _ m)

-- the main of src/server.bend: i => Server.session(turns, Server.open(Own{}, fuel), i). k: its copy of Server.session
def serverMain (k : String) : Def :=
  ⟨"main", All Q1 listBytes (Ref "Live"),
    Lam Q1 (App Q1 (App Q1 (App Q1 (Ref k) serverTurns)
      (App Q1 (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Server.open") own) serverFuel)) (Var 0)), false⟩

-- the program's copy of Server.session, and how the program's names go to main.bend's: out swaps those that differ with names
-- of neither book, and into swaps these with main.bend's (one renaming cannot do it: a name may be one of both books, for
-- different defs)
structure Names where
  session : String
  out : List (String × String)
  into : List (String × String)

-- the name in main.bend's book, and a def of main.bend's book under the program's names
def Names.there (m : Names) (s : String) : String := swap m.into (swap m.out s)
def Names.here (m : Names) (d : Def) : Def := Rename.defn (swap m.out) (Rename.defn (swap m.into) d)

-- the names of the defs that keep S from being the program of src/server.bend, when main.bend's book is B: main is the one
-- above, and each other def is B's, and does not name main
def Names.wrong (m : Names) (B S : Book) : List String :=
  (S.defs.filter fun d => match (if d.k == "main" then some (serverMain m.session) else (Book.get B (m.there d.k)).map m.here) with
    | some e => !(e.k == d.k && e.T == d.T && e.v == d.v && e.o == d.o && (d.k == "main" || d.v.refsIn (· != "main")))
    | none => true).map (·.k) ++
  (if (Book.get S "main").isSome && swaps m.out && swaps m.into && m.there "Do" == "Session_2f_Server_2f_core_3a_Do" &&
      m.there m.session == "Session_2f_Server_2f_impl_3a_Server.session.qvvv_1" then [] else ["main"])

-- the names at the same places of two terms, and then r
def zip : Term → Term → List (String × String) → List (String × String)
  | Ref a, Ref b, r | Lab a, Lab b, r => (a, b) :: r
  | Enu js, Enu ks, r => js.zip ks ++ r
  | Mat a h m, Mat b h' m', r => (a, b) :: zip h h' (zip m m' r)
  | Typ x, Typ x', r | Prj x, Prj x', r | Lam _ x, Lam _ x', r => zip x x' r
  | Ann x y, Ann x' y', r | Term.Min x y, Term.Min x' y', r | Let _ x y, Let _ x' y', r | All _ x y, All _ x' y', r
  | App _ x y, App _ x' y', r | Sig _ x y, Sig _ x' y', r | Tup _ x y, Tup _ x' y', r => zip x x' (zip y y' r)
  | Eql x y z, Eql x' y' z', r | Rwt x y z, Rwt x' y' z', r => zip x x' (zip y y' (zip z z' r))
  | _, _, r => r

-- r, and the pairs of names that differ, of the program S and the book B, when both are walked together from the pairs of
-- todo. seen: the names of S that are done; the number is of steps
def pairs (B S : Book) : Nat → (todo : List (String × String)) → (seen : Std.HashSet String) → (r : List (String × String)) →
    List (String × String)
  | n + 1, (a, b) :: todo, seen, r =>
    if seen.contains a then pairs B S n todo seen r
    else
      let more := match Book.get S a, Book.get B b with
        | some d, some e => zip d.T e.T (zip d.v e.v todo)
        | _, _ => todo
      pairs B S n more (seen.insert a) (if a == b then r else (a, b) :: r)
  | _, _, _, r => r

def names (B S : Book) : Names :=
  let session := match (Book.get S "main").map (·.v) with
    | some (Lam _ (App _ (App _ (App _ (Ref k) _) _) _)) => k
    | _ => ""
  let ps := pairs B S (2 ^ 40) (zip (serverMain session).v (serverMain "Session_2f_Server_2f_impl_3a_Server.session.qvvv_1").v []) {} []
  ⟨session, ps.map fun p => (p.1, p.1 ++ "'"), ps.map fun p => (p.2, p.1 ++ "'")⟩

def missing (B S : Book) : List String := (names B S).wrong B S

private theorem same_def {d e : Def} (h : (e.k == d.k && e.T == d.T && e.v == d.v && e.o == d.o) = true) : e = d := by
  obtain ⟨k, T, v, o⟩ := d
  obtain ⟨k', T', v', o'⟩ := e
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

variable {m : Names}

-- what Names.wrong checks of a def of S
private theorem server_get (h : m.wrong B S = []) (hk : Book.get S k = some d) :
    if k = "main" then d = serverMain m.session
    else (Book.get B (m.there k)).map m.here = some d ∧ d.v.refsIn (· != "main") := by
  rw [get_find] at hk
  have hm := List.mem_of_find?_eq_some hk
  have hd : d.k = k := by simpa using List.find?_some hk
  subst hd
  have h1 := (List.append_eq_nil_iff.1 h).1
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h1
  have h2 := h1 d hm
  by_cases n : d.k = "main"
  · simp only [n, beq_self_eq_true, ite_true] at h2 ⊢
    refine (same_def ?_).symm
    simpa [n] using h2
  · simp only [n, beq_iff_eq, ite_false] at h2 ⊢
    cases hg : (Book.get B (m.there d.k)).map m.here with
    | none => simp [hg] at h2
    | some e =>
      simp only [hg, Bool.not_eq_true, Bool.not_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_imp] at h2
      have h3 : (e.k == d.k && e.T == d.T && e.v == d.v && e.o == d.o) = true ∧ d.v.refsIn (· != "main") = true := by
        have n' : (d.k == "main") = false := by simpa using n
        simp only [n', Bool.false_or] at h2
        revert h2
        cases (e.k == d.k && e.T == d.T && e.v == d.v && e.o == d.o) <;> cases d.v.refsIn (· != "main") <;> simp
      exact ⟨by rw [same_def h3.1], h3.2⟩

-- and of the names
private theorem names_ok (h : m.wrong B S = []) : (Book.get S "main").isSome = true ∧ swaps m.out = true ∧ swaps m.into = true ∧
    m.there "Do" = "Session_2f_Server_2f_core_3a_Do" ∧ m.there m.session = "Session_2f_Server_2f_impl_3a_Server.session.qvvv_1" := by
  have h2 := (List.append_eq_nil_iff.1 h).2
  split at h2
  · rename_i c; simpa [and_assoc] using c
  · cases h2

theorem server_main (h : m.wrong B S = []) : Book.get S "main" = some (serverMain m.session) := by
  have h2 := (names_ok h).1
  cases hg : Book.get S "main" with
  | none => simp [hg] at h2
  | some d => rw [show d = serverMain m.session by simpa using server_get h hg]

-- A session
-- ---------

-- the term t, run in the book B, answers a host that sends the requests qs: it goes to Do{r, k}, r is the first of the replies
-- rs, and k on the next request goes on so. go: the name of Do in B
inductive Talk (B : Book) (go : String) : Term → List (List UInt8) → List (List UInt8) → Prop
  | last : Runs B t (ctor go [bytes r, k]) → Talk B go t [] [r]
  | next : Runs B t (ctor go [bytes r, k]) → Talk B go (App Q1 k (bytes q)) qs rs → Talk B go t (q :: qs) (r :: rs)

theorem turn_runs (h : Turns.turnOf C n t = some (.ask r k)) : Runs C t (ctor "Do" [bytes r, k]) := by
  unfold Turns.turnOf at h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i hva
    have e : v = ctor "Do" [bytes r, k] := by
      unfold Turns.stopOf at h
      split at h
      · cases h
      · obtain ⟨⟨r', k'⟩, ha, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        unfold Turns.askOf at ha
        split at ha
        · split at ha
          · rename_i e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨x, hx, ha⟩ := Option.map_eq_some_iff.1 ha
            cases ha
            rw [unbytes_eq hx]; rfl
          · cases ha
        · cases ha
    subst e
    exact ⟨n, iterate_iff.1 hv, value_iff.1 hva⟩
  · cases h

theorem talk_of_run (h : Turns.runOf C (Turns.turnOf C n t) qs ns = some (.yield rs)) : Talk C "Do" t qs rs := by
  induction qs generalizing n t ns rs with
  | nil =>
    cases ho : Turns.turnOf C n t with
    | none => simp [ho, Turns.runOf] at h
    | some o =>
      cases o with
      | halt => simp [ho, Turns.runOf] at h
      | ask r k =>
        simp only [ho, Turns.runOf, Option.some.injEq, Trace.yield.injEq] at h
        subst h
        exact .last (turn_runs ho)
  | cons q qs ih =>
    cases ho : Turns.turnOf C n t with
    | none => simp [ho, Turns.runOf] at h
    | some o =>
      cases o with
      | halt => simp [ho, Turns.runOf] at h
      | ask r k =>
        cases ns with
        | nil => simp [ho, Turns.runOf] at h
        | cons m ns =>
          simp only [ho, Turns.runOf, Option.map_eq_some_iff] at h
          obtain ⟨tr, h, e⟩ := h
          cases tr with
          | halt => simp [Turns.cons] at e
          | yield rs' =>
            simp only [Turns.cons, Trace.yield.injEq] at e
            subst e
            exact .next (turn_runs ho) (ih h)

theorem talk_of_trace (h : Turns.traceIn C i qs ns = some (.yield rs)) : Talk C "Do" (start i) qs rs := by
  cases ns with
  | nil => simp [Turns.traceIn] at h
  | cons n ns => exact talk_of_run h

-- The program's session in main.bend's book
-- -----------------------------------------

-- main.bend's book under the program's names
def Names.book (m : Names) (B : Book) : Book := Rename.book (swap m.out) (Rename.book (swap m.into) B)

-- a term that does not name main runs in the program as in that book
theorem run_in (h : m.wrong B S = []) (ht : t.refsIn (· != "main")) (r : Runs S t v) :
    Runs (m.book B) t v ∧ v.refsIn (· != "main") := by
  obtain ⟨n, s, hv⟩ := r
  have hg : ∀ k, (k != "main") → Book.get (S.keep (· != "main")) k = Book.get S k := fun k hk => keep_get hk
  have hb : ∀ k d, Book.get S k = some d → (k != "main") → d.v.refsIn (· != "main") := fun k d hk n => by
    have := server_get h hk
    rw [ite_eq_right (by simpa using n)] at this
    exact this.2
  have hs : ∀ k d, Book.get (S.keep (· != "main")) k = some d → Book.get (m.book B) k = some d := by
    intro k d hk
    have n : k ≠ "main" := by
      rintro rfl
      rw [get_find] at hk
      simp [Book.keep, Book.of, find_filter_drop (p := (· != "main")) (k := "main") rfl] at hk
    have := server_get h (keep_sub hk)
    rw [ite_eq_right n] at this
    obtain ⟨-, o1, o2, -⟩ := names_ok h
    rw [Names.book, Rename.get_book (swap_ok o1), Rename.get_book (swap_ok o2), Option.map_map]
    exact this.1
  obtain ⟨s', hr⟩ := s.keep hg hb ht
  exact ⟨⟨n, s'.sub hs, Value.sub hs (Value.keep hg hv hr)⟩, hr⟩

theorem talk_in (h : m.wrong B S = []) (ht : t.refsIn (· != "main")) (k : Talk S go t qs rs) : Talk (m.book B) go t qs rs := by
  induction k with
  | last r => exact .last (run_in h ht r).1
  | next r _ ih =>
    obtain ⟨r', hv⟩ := run_in h ht r
    refine .next r' (ih ?_)
    simp only [ctor, List.foldr, Term.refsIn, refsIn_bytes, Bool.true_and, Bool.and_true] at hv
    simp [Term.refsIn, refsIn_bytes, hv]

theorem swap_bits (h : swaps ps = true) : Rename.term (swap ps) (bits n v) = bits n v := by
  have k {s} (m : s ∈ kept) : swap ps s = s := swap_kept h m
  induction n generalizing v with
  | zero => simp [bits, ctor, Rename.term, k (s := "()") (by decide), k (s := "WNil") (by decide)]
  | succ n ih =>
    by_cases h : v % 2 = 1 <;>
      simp [bits, ctor, Rename.term, k (s := "()") (by decide), k (s := "WCon") (by decide), k (s := "True") (by decide), k (s := "False") (by decide), ih, h]

theorem swap_bytes (h : swaps ps = true) : Rename.term (swap ps) (bytes p) = bytes p := by
  have k {s} (m : s ∈ kept) : swap ps s = s := swap_kept h m
  induction p with
  | nil => simp [bytes, list, ctor, Rename.term, k (s := "()") (by decide), k (s := "Nil") (by decide)]
  | cons b p ih =>
    have : bytes (b :: p) = ctor "Con" [byte b, bytes p] := rfl
    rw [this]; simp [ctor, Rename.term, k (s := "()") (by decide), k (s := "Con") (by decide), ih, byte, swap_bits h]

theorem talk_swap (h : swaps ps = true) (k : Talk (Rename.book (swap ps) B) go t qs rs) : Talk B (swap ps go) (Rename.term (swap ps) t) qs rs := by
  have u : swap ps "()" = "()" := swap_kept h (by decide)
  induction k with
  | last r => exact .last (by simpa [ctor, Rename.term, u, swap_bytes h] using (Rename.runs_iff' (swap_ok h)).1 r)
  | next r _ ih =>
    exact .next (by simpa [ctor, Rename.term, u, swap_bytes h] using (Rename.runs_iff' (swap_ok h)).1 r)
      (by simpa [Rename.term, swap_bytes h] using ih)

-- what main gives on the input q. k: the copy of Server.session
def sessionAt (k : String) (q : List UInt8) : Term :=
  App Q1 (App Q1 (App Q1 (Ref k) serverTurns) (App Q1 (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Server.open") own) serverFuel)) (bytes q)

theorem swap_session (h : swaps ps = true) : Rename.term (swap ps) (sessionAt k q) = sessionAt (swap ps k) q := by
  have k {s} (m : s ∈ kept) : swap ps s = s := swap_kept h m
  simp [sessionAt, serverTurns, serverFuel, own, ctor, Rename.term, swap_bytes h, k (s := "()") (by decide), k (s := "U32.to__nat") (by decide),
    k (s := "U32.lit4294967295") (by decide), k (s := "Session_2f_Server_2f_impl_3a_Server.open") (by decide),
    k (s := "Compiler_2f_Build_2f_impl_3a_Own") (by decide), k (s := "Targets_2f_Wasm_2f_impl_3a_Compiler.fuel") (by decide)]

theorem runs_start (h : m.wrong B S = []) (r : Runs S (start q) v) : Runs S (sessionAt m.session q) v := by
  have e : Eval S (start q) (sessionAt m.session q) :=
    Eval.walk (xs := [(Q1, bytes q)]) (server_main h) (.cons (fun _ => value_bytes) .nil)
      (by simp [serverMain, serverTurns, serverFuel, own, ctor, sessionAt, walk, bindsAt, Quan.live, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine])
  obtain ⟨n, s, hv⟩ := r
  cases s with
  | refl => exact (eval_value e hv).elim
  | step e' s => rw [eval_det e e']; exact ⟨_, s, hv⟩

-- the program answers its host as the session of main.bend's book does
theorem talk_start (h : missing B S = []) (k : Talk S "Do" (start q) qs rs) :
    Talk B "Session_2f_Server_2f_core_3a_Do" (sessionAt "Session_2f_Server_2f_impl_3a_Server.session.qvvv_1" q) qs rs := by
  have k : Talk S "Do" (sessionAt (names B S).session q) qs rs := by
    cases k with
    | last r => exact .last (runs_start h r)
    | next r k => exact .next (runs_start h r) k
  obtain ⟨hm, o1, o2, hd, hs⟩ := names_ok h
  have n : (names B S).session ≠ "main" := fun e => by
    rw [e, Names.there, swap_kept o1 (by decide), swap_kept o2 (by decide)] at hs
    exact absurd hs (by decide)
  have := talk_swap o2 (talk_swap o1 (talk_in h (by simp [sessionAt, serverTurns, serverFuel, own, ctor, Term.refsIn, refsIn_bytes, n]) k))
  rwa [swap_session o1, swap_session o2, show swap _ (swap _ "Do") = _ from hd, show swap _ (swap _ _) = _ from hs] at this

-- What the law's functions make of it
-- -----------------------------------

-- Server.replies(turns, Own{}, fuel, qs): what a client gets of the program
def serverReplies (qs : Term) : Term := repliesOf serverTurns serverFuel qs

theorem live_replies (cl : Book.Closed B) (hS : Contains B serverVersion) (k : Talk B "Session_2f_Server_2f_core_3a_Do" t qs rs) :
    Pars B (App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Live.replies") (Form.texts qs)) t) (Form.texts rs) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Live.replies»
  induction k with
  | last r => exact pars_trans (pars_app .refl (r.pars cl)) (pars_call (xs := [(Q1, _), (Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Live.replies»]; walks))
  | @next t r k q qs rs r1 _ ih =>
    refine pars_trans (pars_app .refl (r1.pars cl)) (pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl hk
      (u := Tup Q1 (Lab "Con") (Tup Q1 (bytes r) (Tup Q1 (App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Live.replies") (Form.texts qs))
        (App Q1 k (bytes q))) (Lab "()")))) (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Live.replies»]; walks)) ?_)
    exact pars_tup .refl (pars_tup .refl (pars_tup ih .refl))

-- the replies that the law speaks of are those of the program
theorem server_replies (cl : Book.Closed B) (hS : Contains B serverVersion)
    (k : Talk B "Session_2f_Server_2f_core_3a_Do" (sessionAt "Session_2f_Server_2f_impl_3a_Server.session.qvvv_1" q) qs rs) :
    Pars B (serverReplies (Form.texts (q :: qs))) (Form.texts rs) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Server.replies»
  have hr := sv hS «serverVersion.Session_2f_Server_2f_impl_3a_Live.run»
  have hl := sv hS «serverVersion.Session_2f_Server_2f_core_3a_Live.run.qvvvvv_1»
  have hs := sv hS «serverVersion.Session_2f_Server_2f_impl_3a_Server.session.qvvv_1»
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _), (Q1, _)]) cl hk
    (u := App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Live.replies") (Form.texts qs)) (sessionAt "Session_2f_Server_2f_impl_3a_Live.run" q))
    (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Server.replies», sessionAt]; walks)) ?_
  refine pars_trans (pars_app .refl (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hr
    (u := sessionAt "Session_2f_Server_2f_core_3a_Live.run.qvvvvv_1" q)
    (by simp only [«serverVersion.Session_2f_Server_2f_impl_3a_Live.run», sessionAt]; walks))) ?_
  refine pars_trans (pars_app .refl (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hl
    (u := sessionAt "Session_2f_Server_2f_core_3a_Server.session.qvvvvvvvv_3" q)
    (by simp only [«serverVersion.Session_2f_Server_2f_core_3a_Live.run.qvvvvv_1», sessionAt]; walks))) ?_
  -- the session of the program goes to the same one
  exact to_plain (pars_app .refl (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hs
    (by simp only [«serverVersion.Session_2f_Server_2f_impl_3a_Server.session.qvvv_1», sessionAt]; walks))) (live_replies cl hS k) plain_texts

-- the program takes 2^32 - 1 requests
theorem turns_pars (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) :
    ∃ t, Pars B serverTurns (Form.nat t) ∧ t = 2 ^ 32 - 1 := by
  have h := sv hS «serverVersion.U32.lit4294967295»
  have l : Pars B (Ref "U32.lit4294967295") (u32 4294967295) := .step (.delta h (cl _ _ h)) .refl
  exact ⟨_, pars_trans (pars_app .refl l) (u32_to_nat cl hb), rfl⟩

theorem talk_some (k : Talk B go t qs rs) : ∃ r, rs.getLast? = some r := by
  have : rs ≠ [] := by cases k <;> simp
  exact ⟨_, List.getLast?_eq_some_getLast this⟩

theorem has_turns (hb : Contains B baseVersion) (hS : Contains B serverVersion) : Has B serverTurns (Ref "Nat") := by
  have h1 := Has.ref (bs hb «baseVersion.U32.to__nat»)
  have h2 := Has.ref (sv hS «serverVersion.U32.lit4294967295»)
  exact ⟨fun _ => rfl, live_app.2 ⟨h1.live, fun _ => h2.live⟩, .app h1.typed h2.typed⟩

-- a book of fewer than 2^26 bytes is compiled: Bytes.are_few(p, 0)
theorem few (cl : Book.Closed B) (hb : Contains B baseVersion) (hC : Contains B compileVersion) (h : p.length < 2 ^ 26) :
    Pars B (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.are__few") (bytes p)) (Ref "U32.lit0")) (Form.bool true) := by
  have h1 := hC «compileVersion.Compiler_2f_Build_2f_impl_3a_Bytes.are__few» (by simp [compileVersion])
  have h2 := hC «compileVersion.Compiler_2f_Build_2f_impl_3a_Bytes.few.go» (by simp [compileVersion])
  have go {p : List UInt8} {v : Nat} (h : v + p.length < 2 ^ 26) : Pars B (App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.few.go") (bytes p))
      (Form.bool true)) (u32 v)) (Form.bool true) := by
    induction p generalizing v with
    | nil => exact pars_call (xs := [(Q1, _), (Q1, _), (Q2, _)]) cl h2 (by simp only [«compileVersion.Compiler_2f_Build_2f_impl_3a_Bytes.few.go», bytes_nil, data_u32]; walks_num; simp [data_u32])
    | cons b p ih =>
      simp only [List.length_cons] at h
      refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q2, _)]) cl h2
        (u := App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.few.go") (bytes p)) (App Q1 (App Q1 (Ref "U32.is__lt") (u32 v)) (Ref "U32.lit67108863")))
          (App Q1 (Ref "U32.inc") (u32 v)))
        (by simp only [«compileVersion.Compiler_2f_Build_2f_impl_3a_Bytes.few.go», bytes_cons]; walks_num; simp [data_u32])) ?_
      have l := u32_is_lt cl hb (X := u32 v) (Y := Ref "U32.lit67108863") .refl (litd «baseVersion.U32.lit67108863») (by omega) (by decide)
      rw [decide_eq_true (by omega : v < 67108863)] at l
      exact pars_trans (pars_app (pars_app .refl l) (u32_inc cl hb)) (ih (by omega))
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl h1
    (u := App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.few.go") (bytes p)) (Form.bool true)) (Ref "U32.lit0"))
    (by simp only [«compileVersion.Compiler_2f_Build_2f_impl_3a_Bytes.are__few»]; walks_num)) ?_
  exact pars_trans (pars_app .refl (lit_pars cl hb «baseVersion.U32.lit0» (by simp [baseVersion]) rfl)) (go (by omega))

end Server

-- the book bk, as the value of List<&2, Def> that Book.read gives of its bytes
def bookForm (bk : Book) : Term := Rename.term impl (Form.defs bk.defs)

namespace Server

variable {B S : Book}

-- what the compiler gives for the bytes of the book bk is Book.build of it, with Compiler.fuel
theorem compiled (hc : Book.Sound B) (hB : Trusted B) (hb : Contains B baseVersion) (h : compileLaw.missing B = [])
    (hw : interp B fuel (write bk) = some (x, k)) (l : (write bk).length < 2 ^ 26) : Pars B (freshOf serverFuel (bookForm bk)) (bytes x) := by
  have cl := hc.2.1
  have hC : Contains B compileVersion := Law.holds h
  have h1 := hC «compileVersion.Targets_2f_Wasm_2f_impl_3a_Compiler.compile» (by simp [compileVersion])
  have h2 := hC «compileVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build» (by simp [compileVersion])
  have h3 := hC «compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.qvvvvvvv_1» (by simp [compileVersion])
  have h4 := hC «compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.read.qvvvvvvv_1» (by simp [compileVersion])
  have h5 := hC «compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.of.qvvvvvvv_1» (by simp [compileVersion])
  have h6 := hC «compileVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Book.build» (by simp [compileVersion])
  have r := (hB.compiles hw).pars cl
  rw [compileOf, impl_compile] at r
  -- the reader gives the book back
  have rd := (Rename.runs_iff' impl_ok).1 (read_write hB.holds.reader (bk := bk))
  rw [impl_some] at rd
  have n : impl "Book.read" = "Book_2f_impl_3a_Book.read" := by rw [← impl_names.2.2.2.2.2.2.1, impl_impl]
  have rd : Pars B (App Q1 (Ref "Book_2f_impl_3a_Book.read") (bytes (write bk))) (Form.some (bookForm bk)) := by
    simpa [Rename.term, n, bookForm] using rd.pars cl
  -- Book.build is that of any target, with WASM's functions
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q2, _)]) cl h6
    (u := App Q2 (App Q1 (App Q1 (Ref "Targets_2f_shared_2f_build_3a_Book.build.qvvvvv_2") runtimeOf) serverFuel) (bookForm bk))
    (by simp only [«compileVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Book.build»]; walks; exact data_iff.2 (Rename.data_term data_defs))) ?_
  refine to_plain (t := App Q2 (Ref "Targets_2f_Wasm_2f_impl_3a_Compiler.compile") (bytes (write bk))) ?_ r plain_bytes
  refine pars_trans (pars_call (xs := [(Q2, _)]) cl h1 (u := App Q2 (App Q1 (Ref "Targets_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") serverFuel) (bytes (write bk)))
    (by simp only [«compileVersion.Targets_2f_Wasm_2f_impl_3a_Compiler.compile», serverFuel]; walks)) ?_
  refine pars_trans (pars_call (xs := [(Q1, _), (Q2, _)]) cl h2
    (u := App Q2 (App Q1 (App Q1 (Ref "Targets_2f_shared_2f_build_3a_Bytes.build.qvvvvvvv_1") own) serverFuel) (bytes (write bk)))
    (by simp only [«compileVersion.Targets_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build»]; walks)) ?_
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q2, _)]) cl h3
    (u := App Q1 (App Q1 (App Q1 (App Q1 (Ref "Targets_2f_shared_2f_build_3a_Bytes.build.read.qvvvvvvv_1") own)
      (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.are__few") (bytes (write bk))) (Ref "U32.lit0"))) serverFuel) (bytes (write bk)))
    (by simp only [«compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.qvvvvvvv_1»]; walks)) ?_
  -- the size is asked before the bytes are read
  refine pars_trans (pars_app (pars_app (pars_app .refl (few cl hb hC l)) .refl) .refl) ?_
  refine pars_trans (pars_call (xs := [(Q1, own), (Q1, Form.bool true), (Q1, serverFuel), (Q1, bytes (write bk))]) cl h4
    (u := App Q1 (App Q1 (App Q1 (App Q2 (Ref "Targets_2f_shared_2f_build_3a_Bytes.build.of.qvvvvvvv_1") own) (Form.bool true)) serverFuel)
      (App Q1 (Ref "Book_2f_impl_3a_Book.read") (bytes (write bk))))
    (by simp only [«compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.read.qvvvvvvv_1»]; walks_num)) ?_
  refine pars_trans (pars_app .refl rd) ?_
  exact pars_call (xs := [(Q2, own), (Q1, Form.bool true), (Q1, serverFuel), (Q1, Form.some (bookForm bk))]) cl h5
    (by simp only [«compileVersion.Targets_2f_shared_2f_build_3a_Bytes.build.of.qvvvvvvv_1», runtimeOf, Form.some]; walks_num)

end Server

-- The running server
-- ------------------

-- what trusted_server asks of main.bend's book, besides Trusted: the laws of the server, and how its compiler is made
def serverLaws : List Law := [compileLaw, clientLaw, partLaw, tellsLaw, workLaw, sameLaw]

-- Book.build and Used, with the fuel of the program, which is the one of the compiler (Compiler.fuel)
def serverFresh (ds : Term) : Term := freshOf serverFuel ds
def usedBy (ds : Term) : Term := usedOf serverFuel ds

-- a host runs the module w as a session: it sends the requests qs, the first one as the input, and has the replies rs, one
-- for each. The model of WASM in B runs w, with any fuel, on any engine
def Serves (B : Book) (w : List UInt8) (qs rs : List (List UInt8)) : Prop :=
  ∃ f e q more, qs = q :: more ∧ Runs B (sessionRun f w q more e) (outcomeOf (.yield rs))

-- Client.module(rs): the bytes that a client puts together from the replies rs
def moduleOf (rs : List (List UInt8)) : Term := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Client.module") (Form.texts rs)

-- the running server. B is the book of src/main.bend, which --verdict accepts and which holds the laws of the server, and S
-- the program of src/server.bend. bin/seed.wasm, wc, writes the module w for S, and a host runs w. Then, for any engine and
-- any of its choices:
-- 1. The module is fresh: the host has sent any requests before, then C, then any others but C. The last reply starts with
--    M, and each has fewer than 2^32 bytes. The bytes m that it puts together from the replies are the module that a
--    compile from nothing gives of the book that the requests before make. They are also the bytes that bin/seed.wasm
--    writes for this book: for each book bk that is the one of these requests and has fewer than 2^26 bytes.
-- 2. The module comes: for any requests before but H there is an n such that a host that sends them, then C, and then N
--    n times has a last reply that starts with M. (The server takes 2^32 - 1 requests in all.)
-- 3. The log is told: the host has sent any requests before but H, then C, then any N and G, and then G for one side of the
--    def k. The last reply r is a permutation of the log of that side in a compile of the book that before makes, and
--    replaying that same log with no fuel on the source of the def gives the object that the compile made; or it says
--    that nothing is known, and then the program of this book has no functions of that side of k.
-- 4. The work is not done again: ks are names of a group of defs that, in the book that before makes, use no other names.
--    The host has sent any requests before but H, then C, then any edits but H, then C again, and then W; and while it sent
--    edits, the def of each name of ks stayed the same, m. The last reply tells the sides ms that the last compile asked the
--    optimizer for, and none of them is a side of a def of ks that the program had at the first C.
sound theorem trusted_server {B S : Book} (hc : Book.check B = .ok ()) (hB : Trusted.missing B = [])
    (hL : ∀ l ∈ serverLaws, l.missing B = []) (hS : Server.missing B (prune S) = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hw : Runs B (wasmRun f wc (write (prune S)) e) (resultOf w)) :
    (∀ before after rs, Serves B w (before ++ [letter 'C'] :: after) rs →
      (∀ q ∈ after, q.head? ≠ some (letter 'C')) → (∃ r ∈ rs.getLast?, r.head? = some (letter 'M')) → (∀ r ∈ rs, r.length < 2 ^ 32) →
      ∃ m : List UInt8, Runs B (moduleOf rs) (bytes m) ∧ Runs B (serverFresh (bookAfter before)) (bytes m) ∧
        ∀ bk f e x, Runs B (bookAfter before) (bookForm bk) → (write bk).length < 2 ^ 26 →
          Runs B (wasmRun f wc (write bk) e) (resultOf x) → x = m) ∧
    (∀ before, (∀ q ∈ before, q.head? ≠ some (letter 'H')) → ∃ n, ∀ rs, before.length + 1 + n < 2 ^ 32 →
      Serves B w (before ++ [letter 'C'] :: List.replicate n [letter 'N']) rs → ∃ r ∈ rs.getLast?, r.head? = some (letter 'M')) ∧
    (∀ before quiet value k rs, before.length + quiet.length + 2 < 2 ^ 32 →
      (∀ q ∈ before, q.head? ≠ some (letter 'H')) → (∀ q ∈ quiet, q.head? = some (letter 'N') ∨ ∃ s j, q = letter 'G' :: s :: j) →
      Serves B w (before ++ [letter 'C'] :: (quiet ++ [letter 'G' :: letter (if value then 'v' else 'c') :: k])) rs →
      ∃ r ∈ rs.getLast?,
        (∃ d lg, Runs B (defOf k (bookAfter before)) (Form.some d) ∧
          (Value B lg ∧ Has B lg logType) ∧
          (∃ q, Has B q (logPermOf (outLogOf (usedBy (bookAfter before)) (sideOf value) d) lg)) ∧
          (∀ v, Plain v → (Runs B (replayLogOf (knownFresh (Form.nat 0) (bookAfter before)) (sideOf value) lg d) v ↔
            Runs B (Form.some (outObjOf (usedBy (bookAfter before)) (sideOf value) d)) v)) ∧
          Runs B (tellLogOf lg) (bytes r)) ∨
        (Runs B unknownOf (bytes r) ∧ Runs B (hasOf (sideOf value) k (usedBy (bookAfter before)) (bookAfter before)) (Form.bool false))) ∧
    (∀ before edits ks rs, before.length + edits.length + 3 < 2 ^ 32 → (∀ q ∈ before ++ edits, q.head? ≠ some (letter 'H')) →
      Runs B (apartOf (bookAfter before) ks) (Form.bool true) →
      (∃ b, ∀ xs ys, edits = xs ++ ys → Runs B (Work.foundOf (bookAfter (before ++ xs))) b) →
      (∀ k ∈ ks, ∃ m, ∀ xs ys, edits = xs ++ ys → Runs B (defOf k (bookAfter (before ++ xs))) m) →
      Serves B w (before ++ [letter 'C'] :: (edits ++ [[letter 'C'], [letter 'W']])) rs →
      ∃ r ∈ rs.getLast?, ∃ ms, Runs B (madeReply ms) (bytes r) ∧ Runs B (newOf serverFuel ms ks (bookAfter before)) (Form.bool true)) := by
  have hB' := Trusted.of_missing hB
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have hT := hB'.types
  have h1 := hL compileLaw (by simp [serverLaws])
  have h3 := hL clientLaw (by simp [serverLaws])
  have h4 := hL partLaw (by simp [serverLaws])
  have h5 := hL tellsLaw (by simp [serverLaws])
  have h6 := hL sameLaw (by simp [serverLaws])
  have h7 := hL workLaw (by simp [serverLaws])
  have hb : Contains B baseVersion := fun d m => Law.holds h3 d (by simp [clientLaw, m])
  have hI : Contains B incrementalVersion := fun d m => Law.holds h3 d (by simp [clientLaw, m])
  have hV : Contains B serverVersion := fun d m => Law.holds h3 d (by simp [clientLaw, m])
  have hE := hB'.sessions
  have hn : Has B serverFuel (Ref "Nat") := by
    obtain ⟨d, hg, hN⟩ := Law.get h1
    have h := Has.ref hg
    rw [hN] at h
    exact h
  have ht := Server.has_turns hb hV
  -- the module of the program, and what its runs give
  obtain ⟨_, hi⟩ := self_host hc hB hs hw
  obtain ⟨m, hm⟩ := hc.compiles_build hB' hi
  have talks {qs rs} (h : Serves B w qs rs) : ∃ q more, qs = q :: more ∧
      Server.Talk B "Session_2f_Server_2f_core_3a_Do" (Server.sessionAt "Session_2f_Server_2f_impl_3a_Server.session.qvvv_1" q) more rs := by
    obtain ⟨f, e, q, more, rfl, r⟩ := h
    obtain ⟨ns, t⟩ := (hc.wasm_is_right hB' hm).1 _ _ _ _ _ r
    exact ⟨q, more, rfl, Server.talk_start hS (Server.talk_of_trace (trace_in hB' cl hb hE t))⟩
  have key {qs rs} (h : Serves B w qs rs) : Pars B (Server.serverReplies (Form.texts qs)) (Form.texts rs) := by
    obtain ⟨q, more, rfl, t⟩ := talks h
    exact Server.server_replies cl hV t
  have some_last {qs rs} (h : Serves B w qs rs) : ∃ r, rs.getLast? = some r :=
    have ⟨_, _, _, t⟩ := talks h
    Server.talk_some t
  -- the same as those of a server that takes these requests, and some more
  obtain ⟨t, pt, et⟩ := Server.turns_pars cl hb hV
  have more {qs rs} (h : Serves B w qs rs) (hl : qs.length < 2 ^ 32) :
      Pars B (servesOf (Form.nat (t - qs.length)) serverFuel (Form.texts qs)) (Form.texts rs) := by
    refine pars_trans (serves_pars cl hb hV) ?_
    rw [Nat.add_sub_cancel' (by omega)]
    exact to_plain (pars_app (pars_app (pars_app (pars_app .refl pt) .refl) .refl) .refl) (key h) plain_texts
  refine ⟨fun before after rs h once last sm => ?_, fun before nh => ?_, fun before quiet value k rs hl nh hq h => ?_,
    fun before edits ks rs hl nh apart found keep h => ?_⟩
  · have P := pars_trans (pars_app .refl (then_pars (after := after) hB' cl hb hV)) (key h)
    have hd := are_done cl hb hV (rs := rs)
    rw [decide_eq_true (p := ∃ r ∈ rs.getLast?, r.head? = some 77) last] at hd
    obtain ⟨hX, m, r1, r2⟩ := client_law hc h3 ht hn (no_compile cl hb hV once) (pars_trans (pars_app .refl P) hd)
      (pars_trans (pars_app .refl P) (small cl hb hV sm))
    refine ⟨m, hX.pars_runs hc (pars_app .refl P) ?_ plain_bytes r1, r2, fun bk f e x hbk l hx => ?_⟩
    · have l := hX.live
      rw [live_app] at l
      exact live_app.2 ⟨l.1, fun _ => plain_texts.live⟩
    · obtain ⟨_, hx⟩ := self_host hc hB hs hx
      have p := pars_trans (pars_app .refl (hbk.pars cl)) (Server.compiled hc hB' hb h1 hx l)
      exact bytes_inj (plain_conv (conv_trans (csym ⟨_, p, .refl⟩) ⟨_, r2.pars cl, .refl⟩) plain_bytes plain_bytes)
  · obtain ⟨m, r⟩ := part_law hc h4 (has_nat hT cl (n := 0)) hn (no_halt cl hb hV nh)
    refine ⟨m, fun rs hl h => ?_⟩
    have p := more h (by simp only [List.length_append, List.length_cons, List.length_replicate]; omega)
    have listOf_ := sv hV «serverVersion.Session_2f_Server_2f_proofs_2f_after_3a_List.of»
    have hq : Has B (Form.texts (before ++ [letter 'C'] :: List.replicate m [letter 'N'])) (Ref "Session_2f_Server_2f_proofs_2f_after_3a_List.of") :=
      (has_requests hT cl hV).at ⟨_, .refl, .step (.delta listOf_ (cl _ _ listOf_)) .refl⟩
    have same := ((((((Law.proved hc h6).app (has_nat hT cl (n := 0))).app
      (has_nat hT cl (n := t - (before ++ [letter 'C'] :: List.replicate m [letter 'N']).length))).app (own_has cl hI)).app hn).app hq).conv hc
    -- a server that takes these requests and no more has a last part, and so has the program
    have c1 : Conv B (servesOf (Form.nat 0) serverFuel (wholeOf before m)) (Form.texts rs) :=
      conv_trans ⟨_, pars_app .refl (whole_pars hB' cl hb hV), .refl⟩ (conv_trans same ⟨_, p, .refl⟩)
    have c2 : Conv B (Form.bool (decide (∃ r ∈ rs.getLast?, r.head? = some 77))) (Form.bool true) :=
      conv_trans (csym ⟨_, are_done cl hb hV, .refl⟩) (conv_trans (csym (conv_app c1)) ⟨_, r.pars cl, .refl⟩)
    have e := plain_conv c2 plain_bool plain_bool
    by_cases d : ∃ r ∈ rs.getLast?, r.head? = some 77
    · exact d
    · rw [decide_eq_false d] at e
      simp [Form.bool, ctor] at e
  · have p := more h (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    obtain ⟨r, hr⟩ := some_last h
    obtain ⟨hX, hor⟩ := tells_law (value := value) (k := k) hc h5 (has_nat hT cl (n := t - (before ++ [letter 'C'] :: (quiet ++
      [letter 'G' :: letter (if value then 'v' else 'c') :: k])).length)) hn (no_halt cl hb hV nh) (all_quiet cl hb hV hq)
    have pr := pars_trans (pars_app .refl (pars_trans (pars_app .refl (logs_pars hB' cl hb hV)) p)) (last_pars cl hb hV hr)
    have same {w} (h : Runs B (lastOf (servesOf (Form.nat (t - (before ++ [letter 'C'] :: (quiet ++
        [letter 'G' :: letter (if value then 'v' else 'c') :: k])).length)) serverFuel (logAfter before quiet value k))) (bytes w)) : w = r :=
      bytes_inj (plain_conv (conv_trans (csym ⟨_, h.pars cl, .refl⟩) ⟨_, pr, .refl⟩) plain_bytes plain_bytes)
    refine ⟨r, hr, ?_⟩
    rcases hor with ⟨d, lg, w, r1, hlg, hperm, hreplay, r2, r3⟩ | ⟨w, r1, r2, r3⟩
    · obtain rfl := same r2
      exact .inl ⟨d, lg, r1, hlg, hperm, hreplay, r3⟩
    · obtain rfl := same r1
      exact .inr ⟨r2, r3⟩
  · have p := more h (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    obtain ⟨r, hr⟩ := some_last h
    obtain ⟨g, hg⟩ := Work.keep_of cl hb (fun d (m : d ∈ existsVersion) => Law.holds h7 d (by simp [workLaw, m])) hV
      (fun q hq => nh q (by simp [hq])) found keep
    obtain ⟨-, ms, v, r1, r2, r3⟩ := Work.work_law hc h7 (has_nat hT cl (n := t - (before ++ [letter 'C'] :: (edits ++ [[letter 'C'], [letter 'W']])).length)) hn
      (no_halt cl hb hV fun q hq => nh q (by simp [hq])) (apart.pars cl) hg
    have pr := pars_trans (pars_app .refl (pars_trans (pars_app .refl (Work.again_pars hB' cl hb hV)) p)) (last_pars cl hb hV hr)
    obtain rfl : v = r := bytes_inj (plain_conv (conv_trans (csym ⟨_, r1.pars cl, .refl⟩) ⟨_, pr, .refl⟩) plain_bytes plain_bytes)
    exact ⟨v, hr, ms, r2, r3⟩
