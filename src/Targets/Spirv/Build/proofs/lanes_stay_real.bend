# lanes: a real state in which the premises of Stay.law hold
# ===========================================================
#
# Stay.law of lanes_main_stay.bend speaks of the state before the first lane. Here it is made from the state between two dispatches of lanes_real_offer.bend by Open.law (`opens.all` of lanes_open.bend): the lane 1 has an offer of the first
# lane, and 4 lanes start. As there, the small control of that state has no program in the buffer 3, so the clause N.Loaded is not shown here.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_open.bend as Op
import ./lanes_real_offer.bend as Re
import ./lanes_shown.bend as Sn

def Began(x: Sigma<S.All, a => N.Means(Re.Turn(), a) & N.Between.lanes(Re.Turn(), a, Re.Bs())>) -> Type:
  match x:
    case (+a, _):
      Op.Opened(None{}, Re.Prog(), Re.Fix(), Sn.Start(), 1, 1, 4n, 4n, Re.Bs(), a)

def made(x: Sigma<S.All, a => N.Means(Re.Turn(), a) & N.Between.lanes(Re.Turn(), a, Re.Bs())>) -> Began(x):
  match x:
    case (+a, (m, h)):
      Op.opens.all(None{}, Re.Prog(), Re.Fix(), Sn.Start(), 1, 1, 4n, 4n, {==}, Op.small.of(Re.Disp(), 8n, 4n, Re.Bs(), Re.fits()), {==}, a, Re.Bs(), m, h)

# ALL PREMISES of Stay.law but N.Loaded, on one state
def premises() -> Gc.And(M.Fits(Re.Disp(), 8n, 4n, Re.Bs()), M.Answered(8n, Re.Bs())) & Began(Re.state()):
  ((Re.fits(), Re.answered()), made(Re.state()))
