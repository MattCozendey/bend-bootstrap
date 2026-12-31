# One step more inside of a block
# ===============================

import Base
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./sim_spec.bend as Ss9

def here(+bs: Ph.Bls(), +s: Fl.State) -> Ss9.Path(0n, bs, Fl.Step.next{s}, s):
  {==}

def step(+bs: Ph.Bls(), +i: Nat, s: Fl.State, +u: Fl.State, l: Ph.Inner(s), h: Ss9.Path(i, bs, Fl.State.step(bs, s), u)) -> Ss9.Path(1n+i, bs, Fl.Step.next{s}, u):
  match s:
    case Fl.State{+c, +e, +js}:
      %Equal.sym(Bool, Ex.Leaver(c), False{}, l) : {Fg.Inner.on(_, z => Fg.Inner.at(i, bs, Fl.State.step(bs, Fl.State{c, e, js}))) == Some{u} : Maybe<&2, Fl.State>}
      h
