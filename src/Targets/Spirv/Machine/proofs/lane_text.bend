import Base
import ../group.bend as G
import ./slice.bend as Sc
import ./touched.bend as To
import ./lane_zones.bend as Lz

# What the text of the lane machine says of its touches
# =====================================================
#
# The premises of lane in ./lane_zones.bend that the solver computes, for a turn, and that no turn changes what a lane knows of itself.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def turn.local() -> Yes(Sc.Code.is_local(G.Group.turn())):
  {==}

# no turn writes the program
def turn.fair() -> Yes(Lz.Sites.fair(To.Code.sites(G.Group.turn(), Nil{}))):
  {==}

# nor does all that a lane does, in the words of the other lanes too
def pass.fair() -> Yes(Lz.Sites.fair(To.Code.sites(G.Group.slice(G.Group.pass()), Nil{}))):
  {==}

def start.fair() -> Yes(Lz.Sites.fair(To.Code.sites(G.Group.slice(G.Group.start()), Nil{}))):
  {==}

def end.fair() -> Yes(Lz.Sites.fair(To.Code.sites(G.Group.slice(G.Group.end()), Nil{}))):
  {==}

# in a pass the number of the lane, its slice, the bank and the number of lanes stay
def pass.leaves() -> Yes(To.Code.leaves(G.Group.slice(G.Group.pass()), [G.Me(), G.Base(), G.Rel(), G.On(), G.Bank(), G.Vars()])):
  {==}
