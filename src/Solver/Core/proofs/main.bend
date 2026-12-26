import Base
import ../run_law.bend as R
import ../main.bend as M
import ../run.bend as Run
import ./run_right.bend as Rr

# The solver's program gives right answers
# ========================================

def run_is_right() -> R.Law.Run(M.main):
  +i => Rr.run_right(i, open => goals => ss => Run.Search.none(open, goals, ss))
