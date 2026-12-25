import Base
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./laws.bend as Lp
import ./solver_meets.bend as M

# Law.Meets, whole
def law_meets() -> Sl.Law.Meets(Sp.solver()):
  M.meets(Lp.Law.Book())
