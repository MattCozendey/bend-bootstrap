# coordinator: the program that runs a pair
# ==========================================
#
# main is a session (README 1.3): each request is a list of operations for the host of the pair (Targets/Pair/Model/raw.bend), and
# the next input is what they answer. It loops over the steps of Targets/Pair/steps.bend, which are in the book of src/main.bend,
# too, with this main (Targets/Pair/live.bend), so this file needs no proofs. The one that it imports closes a law of the model of a host, whose types the steps use.

import Base
import ./Targets/shared/proofs/reach.bend as ReachProof
import ./Targets/shared/target.bend as T
import ./Targets/Pair/steps.bend as St
import ./Targets/Pair/talk.bend as K

# A session asks its host with a constructor whose name is Do (Session/impl.bend). In the book of this program only the names of
# this file have no path before them. So its type is here
type Live is Type:
  Do{+r: T.Bytes(), k: T.Bytes() -> K.After(r, Live)}

def main(i: T.Bytes()) -> Live:
  K.talk(~Live, ~(q => k => Do{q, k}), ~St.State, ~St.step, U32.to_nat(4294967295), St.step(St.start(), i))
