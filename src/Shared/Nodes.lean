import bendtt

-- Nodes
-- =====
--
-- A term's size (AGENTS.md 3.3.7): for F (src/Joining/NeedRun.lean), and to start the
-- largest checks first (src/Shared/Check.lean).

open Term

-- the nodes of a term, as src/Program/impl.bend's Term.size counts them
def Term.nodes : Term → Nat
  | Var _ | Ref _ | Enu _ | Lab _ | Efq | Rfl => 1
  | Ann a b | Let _ a b | Term.Min a b | All _ a b | App _ a b | Sig _ a b | Tup _ a b | Mat _ a b =>
    a.nodes + b.nodes + 1
  | Typ a | Lam _ a | Prj a => a.nodes + 1
  | Eql a b c | Rwt a b c => a.nodes + (b.nodes + c.nodes) + 1
