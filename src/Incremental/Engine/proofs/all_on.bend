# The engine: the program after a turn
# ====================================
#
# After a turn the program is one step from the program before it (On). Or it is one step
# from nothing, with other edits that make the same homes: for a turn that changes the
# layout, or whether the names are full (Way). So what holds of one step holds of a turn.

import Base
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Shared/proofs/kit.bend as K
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu

def Edits() -> Data:
  List<&2, Be.Edit<Ob.Obj>>

# one step from the program o. deep: the depth of the tree of pages
def On(+o: Lk.Linked, +rt: Ob.Obj, +es: Edits(), +deep: Nat) -> Lk.Linked:
  Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))

def runtime(o: Lk.Linked, +rt: Ob.Obj, +es: Edits(), +deep: Nat) -> {Lk.Linked.runtime(On(o, rt, es, deep)) == rt : Ob.Obj}:
  match o:
    case Lk.Linked{rt1, ms, ls, n, t}:
      {==}

def labels(o: Lk.Linked, +rt: Ob.Obj, +es: Edits(), +deep: Nat) -> {Lk.Linked.labels(On(o, rt, es, deep)) == Lb.Labels.less(Ob.Place, Lk.Obj.labels(Lk.Linked.runtime(o)), Lb.Labels.more(Ob.Place, Lk.Obj.labels(rt), Lk.Edits.labels(es, Lk.Linked.labels(o)))) : Lb.Labels}:
  match o:
    case Lk.Linked{_, _, _, _, _}:
      {==}

def count(o: Lk.Linked, +rt: Ob.Obj, +es: Edits(), +deep: Nat) -> {Lk.Linked.count(On(o, rt, es, deep)) == Lk.Edits.count(es, Lk.Linked.count(o)) : Nat}:
  match o:
    case Lk.Linked{rt1, ms, ls, n, t}:
      {==}

# the program l is one step from nothing, with edits that make the homes g
def New(+deep: Nat, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +l: Lk.Linked) -> Data:
  Sigma<&2, &2, Edits(), fs => K.P2({l == On(Lk.Linked.empty(), rt, fs, deep) : Lk.Linked}, K.P2(Tu.Fair(Ob.Obj, fs, Nil{}), {G.Reg.edits(Ob.Obj, fs, Nil{}) == g : G.Reg(Ob.Obj)}))>

# the program l after the edits es of the program o, whose homes are g
def Way(+deep: Nat, +o: Lk.Linked, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +es: Edits(), +l: Lk.Linked) -> Data:
  Either<&2, &2, K.P2({Mk.Starts(o, rt, es) == True{} : Bool}, {l == On(o, rt, es, deep) : Lk.Linked}), New(deep, G.Reg.edits(Ob.Obj, es, g), rt, l)>
