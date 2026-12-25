import Base
import ../../impl.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_work.bend as Wk

# Law.Edit
# ========

def edited(c: V.Compiled, +i: S.Instance, +change: Sl.Change, r: Sp.Represents(c, i)) -> Sp.Represents(V.Solver.edit(c, change), Sl.Instance.change(i, change)):
  match c r:
    case V.Compiled{+j, _, _, _, _} Sp.Compiled.Of{ei, _, _, _, _, _}:
      %Equal.sym(S.Instance, j, i, ei) : Sp.Represents(V.Compiled.of(Sl.Instance.change(_, change)), Sl.Instance.change(i, change))
      Wk.compiled(Sl.Instance.change(i, change))

def law_edit() -> Sl.Law.Edit(Sp.solver(), V.Solver.edit):
  c => i => change => r => edited(c, i, change, r)
