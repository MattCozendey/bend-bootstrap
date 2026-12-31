# A step of a pair, with two machines that do nothing, so that our solver checks the templates of pair_step.bend
# =============================================================================================================

import Base
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as Rc
import ../../body.bend as Bo
import ../../../../Compiler/Flow/spec.bend as Fs
import ./pair_law.bend as Pl
import ./pair_step.bend as St
import ./pair_role.bend as Pr
import ./pair_try.bend as Tr

def real(-u: Unit) -> Pl.Law(~Unit, ~Unit, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}):
  St.step(~Unit, ~Unit, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{})

# What pair_role.bend has of a pair that is a helper, until the whole of it has a use
# -----------------------------------------------------------------------------------

def size(-x: Unit) -> Unit:
  Unit{}

def start(-w: T.Bytes()) -> Unit -> Unit:
  x => x

def names(-q: Fs.Prog) -> Bo.Names:
  Bo.Names{Nil{}, Nil{}}

def real.helper(-u: Unit) -> Unit:
  z = Pr.helper(~Unit, ~Unit, ~Unit, ~Unit, ~Unit, ~Unit, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~size, ~size, ~start, ~start, ~names)
  Unit{}

def real.safe(-u: Unit) -> Unit:
  z = Pr.safe.all(~Unit, ~Unit, ~Tr.read, ~Tr.read, ~Tr.drive, ~Tr.drive, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Unit, ~Unit, ~start, ~start, ~names)
  Unit{}
