import Solver.scripts.Lean.Types

-- Red
-- ===
--
-- Par, Pars and Conv of the Bend theory are the kernel's: a closed value of the type Par<ds, t, u> on
-- data forms is a derivation of Par, and each derivation is such a value. Pars and Conv the same.

open Quan Term

set_option linter.unusedVariables false

namespace Sound

vals parV := cl "Par" [(Q0, Var 0), (Q0, Var 1), (Q0, Var 2)]
vals parsV := cl "Pars" [(Q0, Var 0), (Q0, Var 1), (Q0, Var 2)]
vals cnvV := cl "Conv" [(Q0, Var 0), (Q0, Var 1), (Q0, Var 2)]

variable {B : Book} [Code B] (nm : Naming) [Quans nm]

-- equal classes of forms are equal data
omit [Code B] [Quans nm] in
theorem tm {a b : Term} (h : mk B (termF nm a) = mk B (termF nm b)) : a = b := termF_inj nm (plain_eq (plain_term nm) (plain_term nm) h)
omit [Code B] in
theorem bl {a b : Bool} (h : mk B (Form.bool a) = mk B (Form.bool b)) : a = b := bool_inj' (plain_eq plain_bool plain_bool h)
omit [Code B] [Quans nm] in
theorem md {a b : Option Def} (h : mk B (Form.maybe (defF nm) a) = mk B (Form.maybe (defF nm) b)) : a = b :=
  maybe_inj (defF_inj nm) (plain_eq (plain_maybe fun _ => plain_def nm) (plain_maybe fun _ => plain_def nm) h)

macro "sz" : tactic => `(tactic| (simp only [Tup.sizeOf_spec]; omega))

-- the type k<ds, t, u> on data forms
abbrev relQ (B : Book) (k : String) (ds : List Def) (t u : Term) : Qt B :=
  qApp Q0 (qApp Q0 (qApp Q0 (mk B (Ref k)) (mk B (defsF nm ds))) (mk B (termF nm t))) (mk B (termF nm u))

variable {ds : List Def}

theorem par_of {w t u : Term} (h0 : Val w (relQ nm B "Par" ds t u)) : Par (Book.of ds) t u := by
  generalize hs : sizeOf w = s
  induction s using Nat.strongRecOn generalizing w t u with
  | _ s ih =>
  subst hs
  have g0 := (parV.iff (l := [mk B (defsF nm ds), mk B (termF nm t), mk B (termF nm u)])).1 h0
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨i, _, rfl, s1⟩ := fields_nat.1 s0
    obtain ⟨_, rfl, et, s2⟩ := fields_eql.1 s1
    obtain ⟨_, rfl, eu, s3⟩ := fields_eql.1 s2
    cases fields_end.1 s3
    cases tm nm (b := Var i) et; cases tm nm (b := Var i) eu
    exact .var
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨k, _, rfl, s1⟩ := (fields_name nm).1 s0
    obtain ⟨_, rfl, et, s2⟩ := fields_eql.1 s1
    obtain ⟨_, rfl, eu, s3⟩ := fields_eql.1 s2
    cases fields_end.1 s3
    cases tm nm (b := Ref k) et; cases tm nm (b := Ref k) eu
    exact .ref
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨x, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨x2, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨T, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨T2, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨px, _, rfl, hpx, s5⟩ := fields_val.1 s4
    obtain ⟨pT, _, rfl, hpT, s6⟩ := fields_val.1 s5
    obtain ⟨_, rfl, et, s7⟩ := fields_eql.1 s6
    obtain ⟨_, rfl, eu, s8⟩ := fields_eql.1 s7
    cases fields_end.1 s8
    cases tm nm (b := Ann x T) et; cases tm nm (b := Ann x2 T2) eu
    exact .ann (ih _ (by sz) hpx rfl) (ih _ (by sz) hpT rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨v, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨v2, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨f, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨f2, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨pv, _, rfl, hpv, s6⟩ := fields_val.1 s5
    obtain ⟨pf, _, rfl, hpf, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eu, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := Let q v f) et; cases tm nm (b := Let q v2 f2) eu
    exact .lett (ih _ (by sz) hpv rfl) (ih _ (by sz) hpf rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨q2, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨pq, _, rfl, hpq, s3⟩ := fields_val.1 s2
    obtain ⟨_, rfl, et, s4⟩ := fields_eql.1 s3
    obtain ⟨_, rfl, eu, s5⟩ := fields_eql.1 s4
    cases fields_end.1 s5
    cases tm nm (b := Typ q) et; cases tm nm (b := Typ q2) eu
    exact .typ (ih _ (by sz) hpq rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨a, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨a2, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨b, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨b2, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨pa, _, rfl, hpa, s5⟩ := fields_val.1 s4
    obtain ⟨pb, _, rfl, hpb, s6⟩ := fields_val.1 s5
    obtain ⟨_, rfl, et, s7⟩ := fields_eql.1 s6
    obtain ⟨_, rfl, eu, s8⟩ := fields_eql.1 s7
    cases fields_end.1 s8
    cases tm nm (b := Term.Min a b) et; cases tm nm (b := Term.Min a2 b2) eu
    exact .min (ih _ (by sz) hpa rfl) (ih _ (by sz) hpb rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨A, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨A2, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨B, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨B2, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨pA, _, rfl, hpA, s6⟩ := fields_val.1 s5
    obtain ⟨pB, _, rfl, hpB, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eu, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := All q A B) et; cases tm nm (b := All q A2 B2) eu
    exact .all (ih _ (by sz) hpA rfl) (ih _ (by sz) hpB rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨p, _, rfl, s2⟩ := fields_quan.1 s1
    obtain ⟨f, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨f2, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨pf, _, rfl, hpf, s5⟩ := fields_val.1 s4
    obtain ⟨_, rfl, ep, s6⟩ := fields_eql.1 s5
    obtain ⟨_, rfl, et, s7⟩ := fields_eql.1 s6
    obtain ⟨_, rfl, eu, s8⟩ := fields_eql.1 s7
    cases fields_end.1 s8
    cases tm nm (b := Lam q f) et; cases tm nm (b := Lam p f2) eu
    exact .lam (ih _ (by sz) hpf rfl) (of_decide_eq_true (bl (b := true) (lams_as_q.symm.trans ep)))
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨f, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨f2, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨x, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨x2, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨pf, _, rfl, hpf, s6⟩ := fields_val.1 s5
    obtain ⟨px, _, rfl, hpx, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eu, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := App q f x) et; cases tm nm (b := App q f2 x2) eu
    exact .app (ih _ (by sz) hpf rfl) (ih _ (by sz) hpx rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨A, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨A2, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨B, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨B2, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨pA, _, rfl, hpA, s6⟩ := fields_val.1 s5
    obtain ⟨pB, _, rfl, hpB, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eu, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := Sig q A B) et; cases tm nm (b := Sig q A2 B2) eu
    exact .sig (ih _ (by sz) hpA rfl) (ih _ (by sz) hpB rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨a, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨a2, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨b, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨b2, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨pa, _, rfl, hpa, s6⟩ := fields_val.1 s5
    obtain ⟨pb, _, rfl, hpb, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eu, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := Tup q a b) et; cases tm nm (b := Tup q a2 b2) eu
    exact .tup (ih _ (by sz) hpa rfl) (ih _ (by sz) hpb rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨h, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨h2, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨ph, _, rfl, hph, s3⟩ := fields_val.1 s2
    obtain ⟨_, rfl, et, s4⟩ := fields_eql.1 s3
    obtain ⟨_, rfl, eu, s5⟩ := fields_eql.1 s4
    cases fields_end.1 s5
    cases tm nm (b := Prj h) et; cases tm nm (b := Prj h2) eu
    exact .prj (ih _ (by sz) hph rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨ks, _, rfl, s1⟩ := (fields_names nm).1 s0
    obtain ⟨_, rfl, et, s2⟩ := fields_eql.1 s1
    obtain ⟨_, rfl, eu, s3⟩ := fields_eql.1 s2
    cases fields_end.1 s3
    cases tm nm (b := Enu ks) et; cases tm nm (b := Enu ks) eu
    exact .enu
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨k, _, rfl, s1⟩ := (fields_name nm).1 s0
    obtain ⟨_, rfl, et, s2⟩ := fields_eql.1 s1
    obtain ⟨_, rfl, eu, s3⟩ := fields_eql.1 s2
    cases fields_end.1 s3
    cases tm nm (b := Lab k) et; cases tm nm (b := Lab k) eu
    exact .lab
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨k, _, rfl, s1⟩ := (fields_name nm).1 s0
    obtain ⟨h, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨h2, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨m, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨m2, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨ph, _, rfl, hph, s6⟩ := fields_val.1 s5
    obtain ⟨pm, _, rfl, hpm, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eu, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := Mat k h m) et; cases tm nm (b := Mat k h2 m2) eu
    exact .mat (ih _ (by sz) hph rfl) (ih _ (by sz) hpm rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨_, rfl, et, s1⟩ := fields_eql.1 s0
    obtain ⟨_, rfl, eu, s2⟩ := fields_eql.1 s1
    cases fields_end.1 s2
    cases tm nm (b := Efq) et; cases tm nm (b := Efq) eu
    exact .efq
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨a, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨a2, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨b, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨b2, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨T, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨T2, _, rfl, s6⟩ := (fields_term nm).1 s5
    obtain ⟨pa, _, rfl, hpa, s7⟩ := fields_val.1 s6
    obtain ⟨pb, _, rfl, hpb, s8⟩ := fields_val.1 s7
    obtain ⟨pT, _, rfl, hpT, s9⟩ := fields_val.1 s8
    obtain ⟨_, rfl, et, s10⟩ := fields_eql.1 s9
    obtain ⟨_, rfl, eu, s11⟩ := fields_eql.1 s10
    cases fields_end.1 s11
    cases tm nm (b := Eql a b T) et; cases tm nm (b := Eql a2 b2 T2) eu
    exact .eql (ih _ (by sz) hpa rfl) (ih _ (by sz) hpb rfl) (ih _ (by sz) hpT rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨_, rfl, et, s1⟩ := fields_eql.1 s0
    obtain ⟨_, rfl, eu, s2⟩ := fields_eql.1 s1
    cases fields_end.1 s2
    cases tm nm (b := Rfl) et; cases tm nm (b := Rfl) eu
    exact .rfl
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨e, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨e2, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨P, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨P2, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨f, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨f2, _, rfl, s6⟩ := (fields_term nm).1 s5
    obtain ⟨pe, _, rfl, hpe, s7⟩ := fields_val.1 s6
    obtain ⟨pP, _, rfl, hpP, s8⟩ := fields_val.1 s7
    obtain ⟨pf, _, rfl, hpf, s9⟩ := fields_val.1 s8
    obtain ⟨_, rfl, et, s10⟩ := fields_eql.1 s9
    obtain ⟨_, rfl, eu, s11⟩ := fields_eql.1 s10
    cases fields_end.1 s11
    cases tm nm (b := Rwt e P f) et; cases tm nm (b := Rwt e2 P2 f2) eu
    exact .rwt (ih _ (by sz) hpe rfl) (ih _ (by sz) hpP rfl) (ih _ (by sz) hpf rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨k, _, rfl, s1⟩ := (fields_name nm).1 s0
    obtain ⟨n, _, rfl, s2⟩ := (fields_name nm).1 s1
    obtain ⟨T, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨o, _, rfl, s4⟩ := fields_bool.1 s3
    obtain ⟨_, rfl, eg, s5⟩ := fields_eql.1 s4
    obtain ⟨_, rfl, ec, s6⟩ := fields_eql.1 s5
    obtain ⟨_, rfl, et, s7⟩ := fields_eql.1 s6
    cases fields_end.1 s7
    cases tm nm (b := Ref k) et
    have hg := md nm (b := some ⟨n, T, u, o⟩) ((book_get_q nm).symm.trans eg)
    exact .delta hg (below_closed (bl (b := true) ((is_closed_q nm (d := 0)).symm.trans ec)))
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨x, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨T, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨px, _, rfl, hpx, s3⟩ := fields_val.1 s2
    obtain ⟨_, rfl, et, s4⟩ := fields_eql.1 s3
    cases fields_end.1 s4
    cases tm nm (b := Ann x T) et
    exact .unann (ih _ (by sz) hpx rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨v, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨v2, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨f, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨f2, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨pv, _, rfl, hpv, s6⟩ := fields_val.1 s5
    obtain ⟨pf, _, rfl, hpf, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, et, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, eu, s9⟩ := fields_eql.1 s8
    cases fields_end.1 s9
    cases tm nm (b := Let q v f) et; cases tm nm (eu.trans (inst_q nm))
    exact .unlet (ih _ (by sz) hpv rfl) (ih _ (by sz) hpf rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨p, _, rfl, s2⟩ := fields_quan.1 s1
    obtain ⟨f, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨f2, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨x, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨x2, _, rfl, s6⟩ := (fields_term nm).1 s5
    obtain ⟨pf, _, rfl, hpf, s7⟩ := fields_val.1 s6
    obtain ⟨px, _, rfl, hpx, s8⟩ := fields_val.1 s7
    obtain ⟨_, rfl, et, s9⟩ := fields_eql.1 s8
    obtain ⟨_, rfl, eu, s10⟩ := fields_eql.1 s9
    cases fields_end.1 s10
    cases tm nm (b := App q (Lam p f) x) et; cases tm nm (eu.trans (inst_q nm))
    exact .beta (ih _ (by sz) hpf rfl) (ih _ (by sz) hpx rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨r, _, rfl, s2⟩ := fields_quan.1 s1
    obtain ⟨h, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨h2, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨a, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨a2, _, rfl, s6⟩ := (fields_term nm).1 s5
    obtain ⟨b, _, rfl, s7⟩ := (fields_term nm).1 s6
    obtain ⟨b2, _, rfl, s8⟩ := (fields_term nm).1 s7
    obtain ⟨ph, _, rfl, hph, s9⟩ := fields_val.1 s8
    obtain ⟨pa, _, rfl, hpa, s10⟩ := fields_val.1 s9
    obtain ⟨pb, _, rfl, hpb, s11⟩ := fields_val.1 s10
    obtain ⟨_, rfl, et, s12⟩ := fields_eql.1 s11
    obtain ⟨_, rfl, eu, s13⟩ := fields_eql.1 s12
    cases fields_end.1 s13
    cases tm nm (b := App q (Prj h) (Tup r a b)) et
    cases tm nm (b := App q (App (Quan.fld r q) h2 a2) b2) (eu.trans (congrArg (fun y => qTup Q1 (mk B (Lab "Term.App")) (qTup Q1 (mk B (Form.quan q)) (qTup Q1 (qTup Q1 (mk B (Lab "Term.App")) (qTup Q1 y (qTup Q1 (mk B (termF nm h2)) (qTup Q1 (mk B (termF nm a2)) (mk B (Lab "()")))))) (qTup Q1 (mk B (termF nm b2)) (mk B (Lab "()")))))) quan_fld_q))
    exact .split (ih _ (by sz) hph rfl) (ih _ (by sz) hpa rfl) (ih _ (by sz) hpb rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨k, _, rfl, s2⟩ := (fields_name nm).1 s1
    obtain ⟨h, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨m, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨ph, _, rfl, hph, s5⟩ := fields_val.1 s4
    obtain ⟨_, rfl, et, s6⟩ := fields_eql.1 s5
    cases fields_end.1 s6
    cases tm nm (b := App q (Mat k h m) (Lab k)) et
    exact .hit (ih _ (by sz) hph rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨q, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨j, _, rfl, s2⟩ := (fields_name nm).1 s1
    obtain ⟨k, _, rfl, s3⟩ := (fields_name nm).1 s2
    obtain ⟨h, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨m, _, rfl, s5⟩ := (fields_term nm).1 s4
    obtain ⟨m2, _, rfl, s6⟩ := (fields_term nm).1 s5
    obtain ⟨pm, _, rfl, hpm, s7⟩ := fields_val.1 s6
    obtain ⟨_, rfl, ne, s8⟩ := fields_eql.1 s7
    obtain ⟨_, rfl, et, s9⟩ := fields_eql.1 s8
    obtain ⟨_, rfl, eu, s10⟩ := fields_eql.1 s9
    cases fields_end.1 s10
    cases tm nm (b := App q (Mat k h m) (Lab j)) et; cases tm nm (b := App q m2 (Lab j)) eu
    exact .miss (of_decide_eq_false (bl (b := false) ((name_is_eq_q nm).symm.trans ne))) (ih _ (by sz) hpm rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨P, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨f, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨pf, _, rfl, hpf, s3⟩ := fields_val.1 s2
    obtain ⟨_, rfl, et, s4⟩ := fields_eql.1 s3
    cases fields_end.1 s4
    cases tm nm (b := Rwt Rfl P f) et
    exact .cast (ih _ (by sz) hpf rfl)
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨a, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨a2, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨b, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨b2, _, rfl, s4⟩ := (fields_term nm).1 s3
    obtain ⟨pa, _, rfl, hpa, s5⟩ := fields_val.1 s4
    obtain ⟨pb, _, rfl, hpb, s6⟩ := fields_val.1 s5
    obtain ⟨_, rfl, et, s7⟩ := fields_eql.1 s6
    obtain ⟨_, rfl, eu, s8⟩ := fields_eql.1 s7
    cases fields_end.1 s8
    cases tm nm (b := Term.Min a b) et; cases tm nm (eu.trans (qmin_q nm))
    exact .meet (ih _ (by sz) hpa rfl) (ih _ (by sz) hpb rfl)
  exact (arms_nil.1 g0).elim

theorem par_to {t u : Term} (h : Par (Book.of ds) t u) : ∃ w, Val w (relQ nm B "Par" ds t u) := by
  have mkv {t u w} (h : ∃ p ∈ parV.arms, ∃ b, w = Tup Q1 (Lab p.1) b ∧
      Fields [mk B (defsF nm ds), mk B (termF nm t), mk B (termF nm u)] p.2 b) : ∃ w, Val w (relQ nm B "Par" ds t u) := ⟨w, parV.iff.2 h⟩
  induction h with
  | var  => exact mkv (arm_at 0 rfl (fields_nat.2 ⟨_, _, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩))
  | ref  => exact mkv (arm_at 1 rfl ((fields_name nm).2 ⟨_, _, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩))
  | ann _ _ ipx ipT => obtain ⟨_, hpx⟩ := ipx; obtain ⟨_, hpT⟩ := ipT; exact mkv (arm_at 2 rfl ((fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpx, fields_val.2 ⟨_, _, rfl, hpT, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩))
  | lett _ _ ipv ipf => obtain ⟨_, hpv⟩ := ipv; obtain ⟨_, hpf⟩ := ipf; exact mkv (arm_at 3 rfl (fields_quan.2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpv, fields_val.2 ⟨_, _, rfl, hpf, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | typ _ ipq => obtain ⟨_, hpq⟩ := ipq; exact mkv (arm_at 4 rfl ((fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpq, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩))
  | min _ _ ipa ipb => obtain ⟨_, hpa⟩ := ipa; obtain ⟨_, hpb⟩ := ipb; exact mkv (arm_at 5 rfl ((fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpa, fields_val.2 ⟨_, _, rfl, hpb, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩))
  | all _ _ ipA ipB => obtain ⟨_, hpA⟩ := ipA; obtain ⟨_, hpB⟩ := ipB; exact mkv (arm_at 6 rfl (fields_quan.2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpA, fields_val.2 ⟨_, _, rfl, hpB, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | app _ _ ipf ipx => obtain ⟨_, hpf⟩ := ipf; obtain ⟨_, hpx⟩ := ipx; exact mkv (arm_at 8 rfl (fields_quan.2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpf, fields_val.2 ⟨_, _, rfl, hpx, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | sig _ _ ipA ipB => obtain ⟨_, hpA⟩ := ipA; obtain ⟨_, hpB⟩ := ipB; exact mkv (arm_at 9 rfl (fields_quan.2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpA, fields_val.2 ⟨_, _, rfl, hpB, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | tup _ _ ipa ipb => obtain ⟨_, hpa⟩ := ipa; obtain ⟨_, hpb⟩ := ipb; exact mkv (arm_at 10 rfl (fields_quan.2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpa, fields_val.2 ⟨_, _, rfl, hpb, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | prj _ iph => obtain ⟨_, hph⟩ := iph; exact mkv (arm_at 11 rfl ((fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hph, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩))
  | enu  => exact mkv (arm_at 12 rfl ((fields_names nm).2 ⟨_, _, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩))
  | lab  => exact mkv (arm_at 13 rfl ((fields_name nm).2 ⟨_, _, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩))
  | mat _ _ iph ipm => obtain ⟨_, hph⟩ := iph; obtain ⟨_, hpm⟩ := ipm; exact mkv (arm_at 14 rfl ((fields_name nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hph, fields_val.2 ⟨_, _, rfl, hpm, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | efq  => exact mkv (arm_at 15 rfl (fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩))
  | eql _ _ _ ipa ipb ipT => obtain ⟨_, hpa⟩ := ipa; obtain ⟨_, hpb⟩ := ipb; obtain ⟨_, hpT⟩ := ipT; exact mkv (arm_at 16 rfl ((fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpa, fields_val.2 ⟨_, _, rfl, hpb, fields_val.2 ⟨_, _, rfl, hpT, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | rfl  => exact mkv (arm_at 17 rfl (fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩))
  | rwt _ _ _ ipe ipP ipf => obtain ⟨_, hpe⟩ := ipe; obtain ⟨_, hpP⟩ := ipP; obtain ⟨_, hpf⟩ := ipf; exact mkv (arm_at 18 rfl ((fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpe, fields_val.2 ⟨_, _, rfl, hpP, fields_val.2 ⟨_, _, rfl, hpf, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | unann _ ipx => obtain ⟨_, hpx⟩ := ipx; exact mkv (arm_at 20 rfl ((fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpx, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩))
  | unlet _ _ ipv ipf => obtain ⟨_, hpv⟩ := ipv; obtain ⟨_, hpf⟩ := ipf; exact mkv (arm_at 21 rfl (fields_quan.2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpv, fields_val.2 ⟨_, _, rfl, hpf, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, (inst_q nm).symm, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | beta _ _ ipf ipx => obtain ⟨_, hpf⟩ := ipf; obtain ⟨_, hpx⟩ := ipx; exact mkv (arm_at 22 rfl (fields_quan.2 ⟨_, _, rfl, fields_quan.2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpf, fields_val.2 ⟨_, _, rfl, hpx, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, (inst_q nm).symm, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | hit _ iph => obtain ⟨_, hph⟩ := iph; exact mkv (arm_at 24 rfl (fields_quan.2 ⟨_, _, rfl, (fields_name nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hph, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩))
  | cast _ ipf => obtain ⟨_, hpf⟩ := ipf; exact mkv (arm_at 26 rfl ((fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpf, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩))
  | meet _ _ ipa ipb => obtain ⟨_, hpa⟩ := ipa; obtain ⟨_, hpb⟩ := ipb; exact mkv (arm_at 27 rfl ((fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpa, fields_val.2 ⟨_, _, rfl, hpb, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, (qmin_q nm).symm, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩))
  | lam _ hq ipf => obtain ⟨_, hpf⟩ := ipf; exact mkv (arm_at 7 rfl (fields_quan.2 ⟨_, _, rfl, fields_quan.2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpf, fields_eql.2 ⟨_, rfl, lams_as_q.trans (congrArg (fun b => mk B (Form.bool b)) (decide_eq_true hq)), fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩))
  | @delta k d hg hc => obtain ⟨n, T, v, o⟩ := d; exact mkv (arm_at 19 rfl ((fields_name nm).2 ⟨_, _, rfl, (fields_name nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_bool.2 ⟨_, _, rfl, fields_eql.2 ⟨_, rfl, (book_get_q nm).trans (congrArg (fun b => mk B (Form.maybe (defF nm) b)) hg), fields_eql.2 ⟨_, rfl, (is_closed_q nm (d := 0)).trans (congrArg (fun b => mk B (Form.bool b)) (closed_below hc)), fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩))
  | @split _ h2 _ a2 _ b2 q r _ _ _ iph ipa ipb => obtain ⟨_, hph⟩ := iph; obtain ⟨_, hpa⟩ := ipa; obtain ⟨_, hpb⟩ := ipb; exact mkv (arm_at 23 rfl (fields_quan.2 ⟨_, _, rfl, fields_quan.2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hph, fields_val.2 ⟨_, _, rfl, hpa, fields_val.2 ⟨_, _, rfl, hpb, fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, (congrArg (fun y => qTup Q1 (mk B (Lab "Term.App")) (qTup Q1 (mk B (Form.quan q)) (qTup Q1 (qTup Q1 (mk B (Lab "Term.App")) (qTup Q1 y (qTup Q1 (mk B (termF nm h2)) (qTup Q1 (mk B (termF nm a2)) (mk B (Lab "()")))))) (qTup Q1 (mk B (termF nm b2)) (mk B (Lab "()")))))) quan_fld_q).symm, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩))
  | miss hn _ ipm => obtain ⟨_, hpm⟩ := ipm; exact mkv (arm_at 25 rfl (fields_quan.2 ⟨_, _, rfl, (fields_name nm).2 ⟨_, _, rfl, (fields_name nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hpm, fields_eql.2 ⟨_, rfl, (name_is_eq_q nm).trans (congrArg (fun b => mk B (Form.bool b)) (decide_eq_false hn)), fields_eql.2 ⟨_, rfl, rfl, fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩))

theorem pars_of {w t u : Term} (h0 : Val w (relQ nm B "Pars" ds t u)) : Pars (Book.of ds) t u := by
  generalize hs : sizeOf w = s
  induction s using Nat.strongRecOn generalizing w t u with
  | _ s ih =>
  subst hs
  have g0 := (parsV.iff (l := [mk B (defsF nm ds), mk B (termF nm t), mk B (termF nm u)])).1 h0
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨_, rfl, e, s1⟩ := fields_eql.1 s0
    cases fields_end.1 s1
    cases tm nm e; exact .refl
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨m, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨p, _, rfl, hp, s2⟩ := fields_val.1 s1
    obtain ⟨rest, _, rfl, hrest, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    exact .step (par_of nm hp) (ih _ (by sz) hrest rfl)
  exact (arms_nil.1 g0).elim

theorem pars_to {t u : Term} (h : Pars (Book.of ds) t u) : ∃ w, Val w (relQ nm B "Pars" ds t u) := by
  induction h with
  | @refl t => exact ⟨_, (parsV.iff (l := [mk B (defsF nm ds), mk B (termF nm t), mk B (termF nm t)])).2 (arm_at 0 rfl (fields_eql.2 ⟨_, rfl, rfl, fields_end.2 rfl⟩))⟩
  | @step t _ u p _ ih =>
    obtain ⟨_, hp⟩ := par_to nm (B := B) p; obtain ⟨_, hr⟩ := ih
    exact ⟨_, (parsV.iff (l := [mk B (defsF nm ds), mk B (termF nm t), mk B (termF nm u)])).2 (arm_at 1 rfl ((fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hp, fields_val.2 ⟨_, _, rfl, hr, fields_end.2 rfl⟩⟩⟩))⟩

theorem conv_of {w t u : Term} (h0 : Val w (relQ nm B "Conv" ds t u)) : Conv (Book.of ds) t u := by
  have g0 := (cnvV.iff (l := [mk B (defsF nm ds), mk B (termF nm t), mk B (termF nm u)])).1 h0
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨c, _, rfl, s1⟩ := (fields_term nm).1 s0
    obtain ⟨pa, _, rfl, hpa, s2⟩ := fields_val.1 s1
    obtain ⟨pb, _, rfl, hpb, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    exact ⟨c, pars_of nm hpa, pars_of nm hpb⟩
  exact (arms_nil.1 g0).elim

theorem conv_to {t u : Term} : Conv (Book.of ds) t u → ∃ w, Val w (relQ nm B "Conv" ds t u) := fun ⟨_, p, q⟩ => by
  obtain ⟨_, hp⟩ := pars_to nm (B := B) p; obtain ⟨_, hq⟩ := pars_to nm (B := B) q
  exact ⟨_, (cnvV.iff (l := [mk B (defsF nm ds), mk B (termF nm t), mk B (termF nm u)])).2 (arm_at 0 rfl ((fields_term nm).2 ⟨_, _, rfl, fields_val.2 ⟨_, _, rfl, hp, fields_val.2 ⟨_, _, rfl, hq, fields_end.2 rfl⟩⟩⟩))⟩

end Sound
