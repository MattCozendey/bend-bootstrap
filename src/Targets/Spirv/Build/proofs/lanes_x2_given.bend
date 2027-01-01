# X2: laws of the plan that are shown elsewhere
# ==============================================
#
# ./lanes_x2_dispatch.bend and ./lanes_x2_boots.bend take these as premises.

import Base
import ./lanes_x2_boots.bend as Bo
import ./lanes_x2_dispatch.bend as Di
import ./lanes_x2_rest.bend as Re
import ./lanes_x2_session.bend as Ses

# LAW: the machine alone, behind a dispatch
def rests() -> Di.Rests.law():
  +said => +c => +n => +hs => +z => +xs => +qs => +m => +f => h => Re.rest(said, c, n, hs, z, xs, qs, m, f, h)

# LAW: the program of the session is a legal one
def legal() -> Bo.Legal.law():
  +z => +w => +f => +h => Ses.legal(z, w, f, h)
