# flat: a term with a variable for another one
# ============================================
#
# The law let of weight_spec.bend. The frame puts the value in front of the environment list,
# when the body needs it; a dead value that it does not need does not run at all.

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/lin.bend as Li
import ./bytes.bend as By
import ./weight_nums.bend as Nu
import ./weight_place.bend as Pc
import ./weight_low.bend as Lo
import ./weight_two.bend as Tw
import ./weight_spec.bend as Ws

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Mask() -> Data:
  List<&2, Bool>

# The frame
# ---------

# the code c with the value 1 in front of the list when the mask s has it. two: the value is one
# that is used often, so it must be data
def Bind(two: Bool, +s: Mask(), +c: Cd.Code) -> Cd.Code:
  match two:
    case False{}:
      Nv.Lam.bind(None{}, Bk.Quan.Q1{}, s, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), c)
    case True{}:
      Nv.Lam.bind(None{}, Bk.Quan.Q2{}, s, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), c)

def bind.at(held: Bool, two: Bool, s: Mask(), +c: Cd.Code, +w: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w), hy: Ws.Is.held(Nv.Mask.tail(s), Tw.Got(held))) ->
  {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nv.Mask.tail(s))), Ws.Frame.cost(Bind(two, s, c), Tw.Got(held))), Nat.add(w, Nat.add(78n, Pc.Bare(Nv.Mask.tail(s), 264n, 170n)))) == True{} : Bool}:
  match held two s:
    case False{} False{} Nil{}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Nil{})), Bind(False{}, Nil{}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n264()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n320()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n280()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))
    case False{} False{} Con{True{}, Nil{}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Nil{})), Bind(False{}, Con{True{}, Nil{}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}, {==}, (g1(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g3(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g4(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})))
    case False{} False{} Con{True{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(False{}, Con{True{}, Con{b, r}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}, {==}, (g1(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g3(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g4(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})))
    case False{} False{} Con{False{}, Nil{}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Nil{})), Bind(False{}, Con{False{}, Nil{}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))
    case False{} False{} Con{False{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(False{}, Con{False{}, Con{b, r}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))
    case False{} True{} Nil{}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Nil{})), Bind(True{}, Nil{}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n264()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n320()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n280()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))
    case False{} True{} Con{True{}, Nil{}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Nil{})), Bind(True{}, Con{True{}, Nil{}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}, {==}, (g1(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g3(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g4(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})))
    case False{} True{} Con{True{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(True{}, Con{True{}, Con{b, r}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}, {==}, (g1(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g3(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.list{By.Know.at{2n}, By.Know.nil{}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{0n}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g4(By.Know.list{By.Know.at{2n}, By.Know.nil{}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})))
    case False{} True{} Con{False{}, Nil{}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Nil{})), Bind(True{}, Con{False{}, Nil{}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 264n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n342()}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))
    case False{} True{} Con{False{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(True{}, Con{False{}, Con{b, r}}, c), [By.Know.nil{}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}, {==}, (g1(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g3(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.nil{}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g4(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))
    case True{} False{} Nil{}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nil{})), Ws.Frame.cost(Bind(False{}, Nil{}, c), Tw.Got(True{}))), Nat.add(w, Nat.add(78n, 264n))) == True{} : Bool}, hy)
    case True{} False{} Con{True{}, Nil{}}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nil{})), Ws.Frame.cost(Bind(False{}, Con{True{}, Nil{}}, c), Tw.Got(True{}))), Nat.add(w, Nat.add(78n, 264n))) == True{} : Bool}, hy)
    case True{} False{} Con{True{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(False{}, Con{True{}, Con{b, r}}, c), [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.list{By.Know.at{2n}, By.Know.at{6n}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}, {==}, (g1(By.Know.list{By.Know.at{2n}, By.Know.at{6n}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.list{By.Know.at{2n}, By.Know.at{6n}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g3(By.Know.list{By.Know.at{2n}, By.Know.at{6n}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.list{By.Know.at{2n}, By.Know.at{6n}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g4(By.Know.list{By.Know.at{2n}, By.Know.at{6n}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})))
    case True{} False{} Con{False{}, Nil{}}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nil{})), Ws.Frame.cost(Bind(False{}, Con{False{}, Nil{}}, c), Tw.Got(True{}))), Nat.add(w, Nat.add(78n, 264n))) == True{} : Bool}, hy)
    case True{} False{} Con{False{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(False{}, Con{False{}, Con{b, r}}, c), [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.at{6n}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}, {==}, (g1(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.at{6n}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g3(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.at{6n}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g4(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))
    case True{} True{} Nil{}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nil{})), Ws.Frame.cost(Bind(True{}, Nil{}, c), Tw.Got(True{}))), Nat.add(w, Nat.add(78n, 264n))) == True{} : Bool}, hy)
    case True{} True{} Con{True{}, Nil{}}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nil{})), Ws.Frame.cost(Bind(True{}, Con{True{}, Nil{}}, c), Tw.Got(True{}))), Nat.add(w, Nat.add(78n, 264n))) == True{} : Bool}, hy)
    case True{} True{} Con{True{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(True{}, Con{True{}, Con{b, r}}, c), [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.list{By.Know.at{2n}, By.Know.at{6n}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}}}}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}, {==}, (g1(By.Know.list{By.Know.at{2n}, By.Know.at{6n}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.list{By.Know.at{2n}, By.Know.at{6n}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g3(By.Know.list{By.Know.at{2n}, By.Know.at{6n}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.list{By.Know.at{2n}, By.Know.at{6n}}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}}}}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g4(By.Know.list{By.Know.at{2n}, By.Know.at{6n}}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, (({==}, {==}), {==})), {==})))
    case True{} True{} Con{False{}, Nil{}}:
      K.ff({Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nil{})), Ws.Frame.cost(Bind(True{}, Con{False{}, Nil{}}, c), Tw.Got(True{}))), Nat.add(w, Nat.add(78n, 264n))) == True{} : Bool}, hy)
    case True{} True{} Con{False{}, Con{+b, +r}}:
      (g1, g2) = go
      (g3, g4) = g2
      Lo.block.near(Nat.add(320n, Pc.Charge(Con{b, r})), Bind(True{}, Con{False{}, Con{b, r}}, c), [By.Know.at{6n}, By.Know.at{2n}], 2n, 6n, Nat.add(w, Nat.add(78n, 170n)), Li.lin([Pc.Cost(c, Pc.Size.small{}, [By.Know.at{6n}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n42()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}, {==}, (g1(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.mid{}, [By.Know.at{6n}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n123()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g3(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})),
        Li.lin([Pc.Cost(c, Pc.Size.large{}, [By.Know.at{6n}], 6n, False{}), Pc.Len(r), w], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{Nu.n61()}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}}}}, Li.Ex.add{Li.Ex.k{Nu.n300()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n248()}}}, {==}, (g4(By.Know.at{6n}, By.Know.nil{}, By.Know.nil{}, 6n, False{}, ({==}, {==})), {==})))

def Own(+s: Mask(), +f: Cd.Code, +w: Nat) -> Data:
  {Nat.is_le(Nat.add(Nat.add(320n, Pc.Charge(Nv.Mask.tail(s))), Tw.Top(Nv.Mask.tail(s), f)), Nat.add(w, Nat.add(78n, Pc.Bare(Nv.Mask.tail(s), 264n, 170n)))) == True{} : Bool}

def bind.own(+two: Bool, +s: Mask(), +c: Cd.Code, +w: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w)) -> Own(s, Bind(two, s, c), w):
  Tw.top.le(Nv.Mask.tail(s), Bind(two, s, c), Nat.add(320n, Pc.Charge(Nv.Mask.tail(s))), Nat.add(w, Nat.add(78n, Pc.Bare(Nv.Mask.tail(s), 264n, 170n))), +held => hy => bind.at(held, two, s, c, w, go, hy))

def quan.own(q: Bk.Quan, +s: Mask(), +c: Cd.Code, +w: Nat, go: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w)) -> Own(s, Nv.Lam.bind(None{}, q, s, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), c), w):
  match q:
    case Bk.Quan.Q0{}:
      bind.own(False{}, s, c, w, go)
    case Bk.Quan.Q1{}:
      bind.own(False{}, s, c, w, go)
    case Bk.Quan.Q2{}:
      bind.own(True{}, s, c, w, go)

# The value runs
# --------------

def lives(+raw: Bool, +z: Pc.Size, +q: Bk.Quan, +s: Mask(), +c: Cd.Code, +sv: Mask(), +cv: Cd.Code, +v: Nat, +w: Nat, val: Pc.Claims(Nil{}, None{}, False{}, 0n, sv, cv, v), body: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w)) ->
  Pc.Low(raw, Nv.Mask.or(Nv.Mask.tail(s), sv), Pc.Out.of(raw, Nv.Let.live(q, s, c, sv, cv)), Nat.add(576n, Nat.add(v, w)), z):
  +t = Nv.Mask.tail(s)
  +f = Nv.Lam.bind(None{}, q, s, Cd.Atom.loc{1n}, 2n, Nil{}, Nv.Atom.p(), c)
  +d = Nv.Code.wait(t, sv, f, cv)
  +m = Nat.add(576n, Nat.add(v, w))
  Lo.runs(raw, z, Nv.Mask.or(t, sv), d, m, (%Tw.or.comm(sv, t) : Lo.Lows(_, d, m); Tw.lows.two(t, sv, f, cv, v, w, 78n, 576n, quan.own(q, s, c, w, body), {==}, val)))

# It does not run
# ---------------

def tail.env(s: Mask(), e: By.Know, z: Pc.Size, h: Pc.Is.env(Nv.Mask.tail(s), e, z)) -> Pc.Is.env(s, e, z):
  match s:
    case Nil{}:
      h
    case Con{head, tail}:
      match tail:
        case Nil{}:
          %Equal.sym(By.Know, e, By.Know.nil{}, h) :
            Pc.Is.list(_, z)
          {==}
        case Con{head1, tail1}:
          h

def tail.sum(s: Mask(), z: Pc.Size, +x: Nat, +v: Nat, +w: Nat, h: {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(x, Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(x, Pc.Charge(Nv.Mask.tail(s)))), Nat.add(Nat.add(576n, Nat.add(v, w)), Pc.Low.pot(False{}, Nv.Mask.tail(s), z))) == True{} : Bool}:
  match s z:
    case Nil{} Pc.Size.small{}:
      Li.lin([x, w, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n264()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Ex.k{Nu.n160()}}, {==}, (h, {==}))
    case Nil{} Pc.Size.mid{}:
      Li.lin([x, w, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n320()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Ex.k{Nu.n164()}}, {==}, (h, {==}))
    case Nil{} Pc.Size.large{}:
      Li.lin([x, w, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n280()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Ex.k{Nu.n176()}}, {==}, (h, {==}))
    case Con{_, Nil{}} Pc.Size.small{}:
      Li.lin([x, w, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Ex.k{Nu.n160()}}, {==}, (h, {==}))
    case Con{_, Nil{}} Pc.Size.mid{}:
      Li.lin([x, w, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Ex.k{Nu.n164()}}, {==}, (h, {==}))
    case Con{_, Nil{}} Pc.Size.large{}:
      Li.lin([x, w, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, Li.Ex.k{Nu.n176()}}, {==}, (h, {==}))
    case Con{_, Con{_, +r}} Pc.Size.small{}:
      Li.lin([x, Pc.Len(r), w, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n170()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Ex.k{22n}}, {==}, (h, {==}))
    case Con{_, Con{_, +r}} Pc.Size.mid{}:
      Li.lin([x, Pc.Len(r), w, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n192()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Ex.k{Nu.n70()}}, {==}, (h, {==}))
    case Con{_, Con{_, +r}} Pc.Size.large{}:
      Li.lin([x, Pc.Len(r), w, v], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{Nu.n238()}}}], Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{Nu.n256(), Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n576()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, Li.Ex.k{Nu.n188()}}, {==}, (h, {==}))

def tail.low(+s: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, +z: Pc.Size, go: Pc.Claim(Nil{}, None{}, False{}, 0n, s, c, w, z)) -> Pc.Low(False{}, Nv.Mask.tail(s), c, Nat.add(576n, Nat.add(v, w)), z):
  +e => +k => +late => he => hk => tail.sum(s, z, Pc.Cost(c, z, [e], k, late), v, w, go(e, By.Know.nil{}, By.Know.nil{}, k, late, (tail.env(s, e, z, he), hk)))

def rests(+raw: Bool, +z: Pc.Size, +s: Mask(), +c: Cd.Code, +v: Nat, +w: Nat, body: Pc.Claims(Nil{}, None{}, False{}, 0n, s, c, w)) -> Pc.Low(raw, Nv.Mask.tail(s), Pc.Out.of(raw, Nv.Out.run(Nv.Mask.tail(s), c)), Nat.add(576n, Nat.add(v, w)), z):
  (g1, g2) = body
  (g3, g4) = g2
  Lo.runs(raw, z, Nv.Mask.tail(s), c, Nat.add(576n, Nat.add(v, w)), (tail.low(s, c, v, w, Pc.Size.small{}, g1), (tail.low(s, c, v, w, Pc.Size.mid{}, g3), tail.low(s, c, v, w, Pc.Size.large{}, g4))))

def Ws.let(z, q, raw, x, f, v, w, val, body):
  match q x f:
    case Bk.Quan.Q0{} Nv.Out{_, _, _, _, _} Nv.Out{Nil{}, +c, _, _, _}:
      rests(raw, z, Nil{}, c, v, w, body)
    case Bk.Quan.Q0{} Nv.Out{_, _, _, _, _} Nv.Out{Con{False{}, +s}, +c, _, _, _}:
      rests(raw, z, Con{False{}, s}, c, v, w, body)
    case Bk.Quan.Q0{} Nv.Out{+sv, _, +rv, _, _} Nv.Out{Con{True{}, +s}, +c, _, _, _}:
      lives(raw, z, Bk.Quan.Q0{}, Con{True{}, s}, c, sv, rv, v, w, val, body)
    case Bk.Quan.Q1{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+s, +c, _, _, _}:
      lives(raw, z, Bk.Quan.Q1{}, s, c, sv, cv, v, w, val, body)
    case Bk.Quan.Q2{} Nv.Out{+sv, +cv, _, _, _} Nv.Out{+s, +c, _, _, _}:
      lives(raw, z, Bk.Quan.Q2{}, s, c, sv, cv, v, w, val, body)
