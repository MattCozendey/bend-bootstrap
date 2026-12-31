# A step of a pair, with two machines that do nothing, so that our solver checks the templates of pair_step.bend
# =============================================================================================================

import Base
import ../../../shared/reach.bend as Rc
import ./pair_law.bend as Pl
import ./pair_step.bend as St
import ./pair_try.bend as Tr

def real(-u: Unit) -> Pl.Law(~Unit, ~Unit, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}):
  St.step(~Unit, ~Unit, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{})
