# A pair of two right roles is a right role, for two machines that do nothing. So our solver checks the templates of pair_step.bend, pair_role.bend and pair_main.bend
# ==================================================================================================================================================================

import Base
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as Rc
import ../../body.bend as Bo
import ../../nest.bend as Ne
import ../../../../Compiler/Flow/spec.bend as Fs
import ./pair_law.bend as Pl
import ./pair_step.bend as St
import ./pair_main.bend as Pm
import ./pair_try.bend as Tr

def size(x: Unit) -> Unit:
  x

def start(-w: T.Bytes()) -> Unit -> Unit:
  x => x

def names(-q: Fs.Prog) -> Bo.Names:
  Bo.Names{Nil{}, Nil{}}

def real.step(-u: Unit) -> Pl.Law(~Unit, ~Unit, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}):
  St.step(~Unit, ~Unit, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{})

def real(-u: Unit) -> Ne.Pair.is_role(~Unit, ~Unit, ~Unit, ~Unit, ~Unit, ~Unit, ~size, ~size, ~start, ~start, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~names):
  Pm.role(~Unit, ~Unit, ~Unit, ~Unit, ~Unit, ~Unit, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~size, ~size, ~start, ~start, ~names)
