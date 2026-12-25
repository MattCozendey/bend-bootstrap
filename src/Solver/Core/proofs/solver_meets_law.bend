import Base
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./laws.bend as Lp
import ./part_law.bend as Pl
import ./solver_meets.bend as M

# Law.Meets, from Law.Part (./part_law.bend), which is not proven yet: nothing makes a part of the form cut yet
def law_meets(~cut: Pl.Law.Part()) -> Sl.Law.Meets(Sp.solver()):
  M.meets(Lp.Law.Book(), cut)
