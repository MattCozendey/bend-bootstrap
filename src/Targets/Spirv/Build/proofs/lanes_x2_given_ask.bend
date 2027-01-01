# X2: a law of the plan that is shown elsewhere
# ==============================================
#
# ./lanes_x2_ask.bend takes it as a premise.

import Base
import ./lanes_x2_ask.bend as Ask
import ./lanes_x2_rest.bend as Re

# LAW: the machine alone, behind an answer
def rests() -> Ask.Rests.law():
  +said => +c => +n => +hs => +z => +xs => +qs => +m => +f => h => Re.rest(said, c, n, hs, z, xs, qs, m, f, h)
