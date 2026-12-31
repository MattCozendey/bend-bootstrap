import Base
import ./Targets/shared/proofs/reach.bend as ReachProof
import ./Targets/shared/target.bend as T
import ./Targets/shared/outcome.bend as Oc
import ./Targets/Pair/Model/host.bend as H
import ./Targets/Pair/talk.bend as K

type Live<f: T.Bytes() -> Type> is Type:
  Do{r: T.Bytes(), k: @a: T.Bytes() -> f(a)}

# a request for each input that is not empty
def step(s: Bool, a: T.Bytes()) -> H.Pulse<Bool>:
  match a:
    case Nil{}: H.Pulse.end{s, Oc.Outcome.halt{Nil{}, Nil{}}}
    case Con{b, rest}: H.Pulse.reply{s, Con{b, rest}}

def main(+i: T.Bytes()) -> K.Rest(~(f => Live<f>), ~Bool, ~step, U32.to_nat(4294967295), step(True{}, i)):
  K.talk(~(f => Live<f>), ~(f => q => k => Do{q, k}), ~Bool, ~step, U32.to_nat(4294967295), step(True{}, i))
