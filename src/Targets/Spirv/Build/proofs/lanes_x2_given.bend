# X2: laws of the plan that are shown elsewhere
# ==============================================
#
# ./lanes_x2_ask.bend, ./lanes_x2_dispatch.bend and ./lanes_x2_boots.bend take these as premises.

import Base
import ./lanes_x2_ask.bend as Ask
import ./lanes_x2_boots.bend as Bo
import ./lanes_x2_dispatch.bend as Di
import ./lanes_x2_rest.bend as Re
import ./lanes_x2_session.bend as Ses

# LAW: the machine alone, behind an answer
def rests.ask() -> Ask.Rests.law():
  +said => +c => +n => +hs => +z => +xs => +qs => +m => +f => +h => Re.rest(said, c, n, hs, z, xs, qs, m, f, h)

# LAW: the same for a dispatch
def rests() -> Di.Rests.law():
  +said => +c => +n => +hs => +z => +xs => +qs => +m => +f => +h => Re.rest(said, c, n, hs, z, xs, qs, m, f, h)

# LAW: the program of the session is a legal one
def legal() -> Bo.Legal.law():
  +z => +w => +f => +h => Ses.legal(z, w, f, h)
